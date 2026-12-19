# Transparent protocol

Transparent funds were protected only by ECDSA over secp256k1, which a large enough quantum computer
breaks. Since NU8, deployed by [ZIP 280](https://zips.z.cash/zip-0280), a transparent output can
be spent with a post-quantum signature. That is the interim protocol's transparent part. It is
specified in:

- [ZIP 273](https://zips.z.cash/zip-0273), "Post-Quantum Transparent Protocol".
- [ZIP 274](https://zips.z.cash/zip-0274), "Bonsai: A Post-Quantum Transparent Signature Scheme".
  Bonsai is the hash-based signature scheme that post-quantum transparent outputs are spent with.
  It keeps the structure of SLH-DSA, with BLAKE2s and BLAKE2b-512 as its hashes, and with
  parameters sized so that a hardware wallet can set up a key and sign within seconds.
- [ZIP 333](https://zips.z.cash/zip-0333), "Post-Quantum Transparent Key and Address
  Derivation". It specifies how a signer derives Bonsai keys through ZIP 32, the receivers
  and addresses of those keys, and the window of key indices that a wallet issues and watches.

This page so far only points to those documents. The study's page on [Bonsai](auth-bonsai.md)
prices a Bonsai verifier as a circuit.
