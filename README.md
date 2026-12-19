# Post-Quantum Zcash

This repository holds work on designs for post-quantum security of Zcash. It is
intended to be a clearinghouse for cross-org collaboration. It started as documentation
of a particular proposal by Daira-Emma Hopwood, but now includes and references
complementary work from other contributors, such as [Bonsai](https://github.com/valargroup/bonsai)
from Valar Group.

It is a strength of Zcash that almost all of its cryptographic design has been carried
out collaboratively and in public. No decision has been taken on whether to adopt any
part of the designs described here, and doing so would require community consensus.

Several candidate proof systems and commitment schemes are described, with
comparative analyses. Not all of them are practically deployable, and the
fast-moving situation wrt knowledge about potential discrete-logarithm
vulnerabilities inevitably means that the trade-offs between approaches will change.

Three proof system variants are leading candidates: Kishu is lattice-based, and
Hinoki and Tanuki are hash-based. Hinoki has a prototype implementation; Kishu and
Tanuki are performance models only. The prose may currently over-emphasize Kishu,
which will be fixed.

The book is the primary document. The models, data and notes that it draws on live
beside it in this repository. This repo will eventually include
[formal verification](book/src/formal-verification.md) of the claims made about candidate
designs.

## Documentation

- [The Post-Quantum Zcash Book](https://zcash.github.io/pqzcash/), built from `book/` and
  published by the book workflow.

## Contributors

Major contributors to the book and/or the Lean formalization are listed in the `authors`
field of [`book/book.toml`](book/book.toml).

## License

Copyright 2026 Zcash Protocol Developers.

All code in this workspace is licensed under either of

 * Apache License, Version 2.0, ([LICENSE-APACHE](LICENSE-APACHE) or http://www.apache.org/licenses/LICENSE-2.0)
 * MIT license ([LICENSE-MIT](LICENSE-MIT) or http://opensource.org/licenses/MIT)

at your option.

### Contribution

Unless you explicitly state otherwise, any contribution intentionally
submitted for inclusion in the work by you, as defined in the Apache-2.0
license, shall be dual licensed as above, without any additional terms or
conditions.
