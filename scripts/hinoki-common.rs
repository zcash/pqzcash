// Test-only submodule of proof::tests::known_answers in the pinned common checkout.
// Export the compiled equations in Relation.parse's interchange format. This is
// independent of the chunked encoding Rust hashes to obtain circuit_digest().
use super::*;
use crate::circuit::{
    binary_circuit::{Affine, Wire},
    relation::BoundBits,
};
use ff::PrimeField;
use std::{fs, path::PathBuf};

#[derive(Default)]
struct Bytes(Vec<u8>);

impl Bytes {
    fn put(&mut self, bytes: &[u8]) {
        self.0.extend_from_slice(bytes);
    }

    fn number(&mut self, n: usize) {
        self.put(&(n as u64).to_le_bytes());
    }

    fn affine(&mut self, circuit: &BinaryCircuit, form: &Affine) {
        self.0.push(u8::from(form.constant()));
        self.number(circuit.wires(form).len());
        for wire in circuit.wires(form) {
            let (tag, index) = match wire {
                Wire::Witness(i) => (0, i),
                Wire::Derived(i) => (1, i),
            };
            self.0.push(tag);
            self.put(&index.to_le_bytes());
        }
    }

    fn binary(&mut self, key: &HinokiKey) {
        let r = &key.relation;
        let c = &r.binary;
        let placement = r.separated_binary.as_ref().unwrap();
        assert!(c.hidden.is_empty() && c.additions.is_empty() && !c.derived.is_empty());
        assert_eq!(c.gates.len(), c.gate_count());
        self.put(b"binary circuit placement v1");
        self.number(r.binary_start);
        self.put(b"bitz-binary-circuit-v2");
        self.number(c.derived.len());
        for d in &c.derived {
            self.affine(c, d);
        }
        self.number(c.bits);
        self.number(c.inputs.len());
        for input in &c.inputs {
            self.put(&input.to_le_bytes());
        }
        self.number(c.gates.len());
        for (gate, factors, through) in c.scheduled_gates() {
            self.put(&gate.output.to_le_bytes());
            self.number(through);
            self.affine(c, &gate.linear);
            self.0.push(u8::from(factors.is_some()));
            if let Some(pair) = factors {
                for factor in pair {
                    self.affine(c, factor);
                }
            }
        }
        self.number(c.bindings.len());
        for b in &c.bindings {
            for n in [b.start, b.bits, b.cell.0, b.cell.1] {
                self.number(n);
            }
        }
        self.put(b"separated binary witness v1");
        for n in [
            placement.arithmetic_bits,
            placement.projection_start,
            placement.end,
            c.bits,
        ] {
            self.number(n);
        }
        for i in 0..c.bits {
            self.put(&u32::try_from(placement.address(i)).unwrap().to_le_bytes());
        }
        self.number(placement.bindings.len());
        for b in &placement.bindings {
            self.number(b.start);
            self.number(b.width);
            match b.bits {
                BoundBits::Cell(slot) => {
                    self.0.push(0);
                    self.number(slot.bit());
                    self.number(slot.width());
                }
                BoundBits::Constant(bytes) => {
                    self.0.push(1);
                    self.put(&bytes);
                }
            }
        }
    }

    fn relation(&mut self, key: &HinokiKey) {
        let r = &key.relation;
        for n in [
            r.bits,
            r.rows,
            r.advice_len,
            r.slots.len(),
            r.equations.len(),
            r.products.len(),
            r.public.len(),
            r.instance_columns,
        ] {
            self.number(n);
        }
        for slot in &r.slots {
            self.number(slot.bit());
            self.number(slot.width());
        }
        let form = |out: &mut Self, range: &std::ops::Range<u32>| {
            let terms = r.indexed_terms(range);
            out.number(terms.len());
            for (slot, coeff) in terms {
                out.put(&slot.to_le_bytes());
                out.put(&r.coefficients()[coeff as usize].to_repr());
            }
        };
        for e in &r.equations {
            self.put(&r.coefficient(e.constant).to_repr());
            form(self, &e.linear);
        }
        if r.factored {
            self.put(b"factored Pallas gates v1");
        }
        for run in r.product_runs() {
            for (product, factors) in run.iter() {
                self.number(product.equation as usize);
                if r.factored {
                    self.number(factors.len());
                }
                for factor in factors {
                    form(self, &factor);
                }
                self.put(&r.coefficient(product.coefficient).to_repr());
            }
        }
        for &(equation, cell) in &r.public {
            self.number(equation);
            self.put(&cell.to_le_bytes());
        }
        self.put(b"BitZ instance shape v1");
        self.number(r.instance_shape.columns.len());
        for column in &r.instance_shape.columns {
            self.number(column.len());
            for cell in column {
                self.put(&match cell {
                    InstanceValue::Field => [0, 0],
                    InstanceValue::Unsigned(n) => [1, *n],
                    InstanceValue::Signed(n) => [2, *n],
                });
            }
        }
        if r.binary.bit_count() != 0 {
            self.binary(key);
        }
        if !r.bit_products.is_empty() {
            self.put(b"batched Pallas bit products v1");
            self.number(r.bit_products.len());
            for p in &r.bit_products {
                self.number(p.equation as usize);
                for slot in [p.output, p.left, p.right] {
                    self.put(&slot.to_le_bytes());
                }
            }
        }
        if !r.selections.is_empty() {
            self.put(b"shared Pallas point selection v2");
            self.number(r.selections.len());
            for s in &r.selections {
                self.number(s.rows.len());
                for x in s.coefficients.iter().flatten().flatten() {
                    self.put(&x.to_repr());
                }
                for row in &s.rows {
                    self.number(row.equation);
                    for slot in row.low.iter().chain(&row.middle).chain(&row.high) {
                        self.0.push(u8::from(slot.is_some()));
                        if let Some(index) = slot {
                            self.put(&index.to_le_bytes());
                        }
                    }
                }
            }
        }
    }
}

fn export_key(name: &str, key: &HinokiKey) {
    let dir = PathBuf::from(std::env::var_os("HINOKI_OUT").unwrap());
    let mut out = Bytes::default();
    out.put(&key.key_digest());
    out.put(&key.circuit_digest());
    out.put(&[key.shape.log_rows() as u8, key.shape.log_bits() as u8]);
    assert_eq!(key.beep.fold_raise(), 0);
    out.put(&key.beep.frame());
    // The compiler chooses the order. Lean reconstructs every reference
    // to this table from the full field elements in the relation.
    out.number(key.relation.coefficients().len());
    for coefficient in key.relation.coefficients() {
        out.put(&coefficient.to_repr());
    }
    out.relation(key);
    fs::write(dir.join(format!("{name}.key")), out.0).unwrap();
}

fn export(name: &str, key: HinokiKey, instance: &[&[Fp]]) {
    let dir = PathBuf::from(std::env::var_os("HINOKI_OUT").unwrap());
    let file = format!("{name}_proof.bin");
    let bytes = check_stored_proof(&key, &file, instance, || unreachable!());
    // The Lean driver checks these same cases and their rejection stages.
    assert!(HinokiProof::from_bytes(&key, &bytes[..bytes.len() - 1]).is_none());
    let seeded = [&bytes[..32], &[0; 32], &bytes[32..]].concat();
    assert!(HinokiProof::from_bytes(&key, &seeded).is_none());
    let mut extra = bytes.clone();
    extra.push(0);
    assert!(HinokiProof::from_bytes(&key, &extra).is_none());
    if name == "binary_circuit" {
        let proof = HinokiProof::from_bytes(&key, &bytes).unwrap();
        assert!(!key.verify(&[&[Fp::from(256)]], &proof));
        let mut changed = bytes.clone();
        *changed.last_mut().unwrap() ^= 1;
        let proof = HinokiProof::from_bytes(&key, &changed).unwrap();
        assert!(!key.verify(instance, &proof));
    }
    export_key(name, &key);
    fs::write(dir.join(format!("{name}.proof")), bytes).unwrap();
}

#[test]
fn export_known_answers() {
    let shape = InstanceShape::unbounded([3]);
    let mut product = key(4, &StaticCircuit, shape, BinaryCircuit::default());
    export_key("product_gate", &product);
    let dir = PathBuf::from(std::env::var_os("HINOKI_OUT").unwrap());
    product.beep = product.beep.with_fold_raise(16).unwrap();
    fs::write(dir.join("product_gate.raised"), product.key_digest()).unwrap();
    let (cells, public, _) = valid_words();
    assert_eq!(public, [Fp::from(77)]);
    let shape = InstanceShape::new([[InstanceValue::Unsigned(8)]]);
    export(
        "binary_circuit",
        key(4, &cells, shape, word_circuit()),
        &[&public],
    );
    let lookup = key(
        11,
        &MixedLookups::valid(),
        InstanceShape::unbounded([]),
        BinaryCircuit::default(),
    );
    export("indexed_lookup", lookup, &[]);
}
