# Interim PQ protocol

The interim post-quantum protocol is the one intended to be deployed first. It uses v7
transactions ([ZIP 248](https://zips.z.cash/zip-0248)), and has two parts:

- The [transparent protocol](interim-transparent.md) allows transparent PQ inputs to
  be spent via post-quantum signatures and transparent PQ outputs to be created, as defined
  in [ZIP 273](https://zips.z.cash/zip-0273).
- The [shielded protocol](interim-shielded.md) allows Sprout, Sapling, Orchard, or Ironwood
  notes to be spent and Ironwood outputs to be created, via the
  [SproutToIronwood](statement-sprout-recovery.md),
  [SaplingToIronwood](statement-sapling-recovery.md),
  [OrchardToIronwood](statement-orchard-recovery.md), or
  [IronwoodJoinSplit](statement-ironwood-joinsplit.md) circuits.
