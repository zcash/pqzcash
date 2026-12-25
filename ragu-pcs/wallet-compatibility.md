# Wallet compatibility with the recovery statements

The recovery statements are the SproutRecovery, SaplingRecovery, and OrchardRecovery
statements. Each ties a spend's authority to a secret that a key is derived from by hashing. A key
is a [*witnessed key*](recovery-security.md#witnessed-keys-and-lone-keys) where its holder has
such a secret, and a *lone key* where the holder does not. As the statements stand, each serves
witnessed keys. The SaplingRecovery statement also serves a lone key where its holder has
$\mathsf{ask}$, in a statement that takes at most a
[limit](statement-sapling-recovery.md#the-pre-quantum-spend-limit) out of the Sapling pool.
Consensus sets the limit.

So a wallet is compatible with a recovery statement when it left a user holding a witnessed key.
This page surveys that, by wallet and by the kind of backup that the wallet makes. Most of it is
about Sapling keys, which is where wallets differ most.

[Spending under a lone Sapling key](#spending-under-a-lone-sapling-key) says what a user can still
do who was left with a lone Sapling key.

The survey is a first reading of the wallets' sources, at the revisions under
[References](#references). It has not been checked with the wallets' authors. It does not say how
many notes each case holds, or how much value. [What is not read](#what-is-not-read) lists the
gaps.

## What makes a key witnessed

**Sapling.** The [SaplingRecovery statement](statement-sapling-recovery.md) derives
$\mathsf{ask}$ in one of two ways. The first is from a spending key $\mathsf{sk}$, as § 4.2.2 of
the protocol specification [\[Zcash\]](#ref-zcash) derives it. The second is one hardened step of
ZIP 32 [\[ZIP-32\]](#ref-zip32) from the extended spending key of a parent. The statement takes
$\mathsf{nk}$ as a witness. So a Sapling key is a witnessed key if and only if its holder has one of
these:

- the spending key $\mathsf{sk}$;
- the extended spending key of the key's parent; or
- a seed, since a seed gives every key on the path below it.

The path does not matter, provided that its last step is a hardened one. A note at an internal
address is served by the same witness, since ZIP 32 derives an internal key with the same
$\mathsf{ask}$.

**Orchard.** The [OrchardRecovery statement](statement-orchard-recovery.md) derives the keys from
a spending key $\mathsf{sk}$. ZIP 32 derives every Orchard key as an $\mathsf{sk}$, so a key that a
wallet made by ZIP 32 is a witnessed key.

**Sprout.** The [SproutRecovery statement](statement-sprout-recovery.md) hashes the spending key
$\mathsf{a_{sk}}$ to the paying key. A Sprout spending key is itself the secret, so it is a
witnessed key.

**Ironwood.** The [IronwoodJoinSplit](statement-ironwood-joinsplit.md) is not a recovery statement,
but it has the OrchardRecovery statement's conditions for the keys. So what this page says of an
Orchard key holds as well for a key of the Ironwood pool under the interim protocol.

## Summary

| Wallet | What the user kept | The key is |
| --- | --- | --- |
| zcashd | the wallet file, or an export of the whole wallet | witnessed |
| zcashd | the result of `z_exportkey` for an address | lone |
| ZecWallet (full node) | the file from "Backup wallet.dat" | witnessed |
| ZecWallet (full node) | the file from "Export All Private Keys" | lone |
| ZecWallet Lite | the seed phrase, or the wallet file | witnessed |
| ZecWallet Lite | the result of `export` for an address | lone |
| ZecPaperWallet | an ordinary paper wallet | witnessed |
| ZecPaperWallet | a vanity address | lone |
| YWallet, Zkool | the seed phrase | witnessed |
| Ledger device with the Zondax application | the device's recovery phrase | witnessed |
| a FROST wallet for Orchard or Ironwood notes | a share of a group's key | lone |
| any wallet | an extended spending key that was pasted in, without its source | lone |

A key keeps its kind when it moves. A lone key that one wallet exported is a lone key in every
wallet that imports it.



## What a lone extended spending key holds

The most common type of lone key is a Sapling extended spending key that was exported by itself. By
ZIP 32, such a key is $\mathsf{ask}$, $\mathsf{nsk}$, $\mathsf{ovk}$, $\mathsf{dk}$, and a chain
code. The extended full viewing key of the same address is $\mathsf{ak}$, $\mathsf{nk}$,
$\mathsf{ovk}$, $\mathsf{dk}$, and the same chain code. The two differ only by discrete logarithms.

Compare a user who has only the extended spending key with a holder of the extended full viewing
key. The first does not hold any hashed secret that the second lacks. Once discrete logarithms can
be found, a statement's conditions cannot tell the two apart. Both hold $\mathsf{dk}$ and
the chain code, which a holder of the plain full viewing key or of an incoming viewing key does not
have.

A lone key spends by the Sapling protocol's own Spend statement for as long as that statement is
accepted. After that, it spends as the next section says.

## Spending under a lone Sapling key

The key binding of the SaplingRecovery statement does not serve a lone key. The statement has one
facility that does, the [pre-quantum spend
limit](statement-sapling-recovery.md#the-pre-quantum-spend-limit). Consensus gives the statement a
limit, and a statement that takes at most that value out of the Sapling pool does not have to derive
$\mathsf{ask}$. It accepts any $\mathsf{ask}$ for the key's $\mathsf{ak}$, as the Sapling protocol's
Spend statement does.

- **What a user can spend.** Notes in a statement that takes at most the limit out of the Sapling
  pool. The limit is on the statement's total, over both of its inputs. The user needs
  $\mathsf{ask}$, which an extended spending key has.
- **What a user cannot spend.** A note of more value than the limit. A note is spent whole, so it
  cannot be recovered in parts.
- **Which lone keys are not served at all.** A key that is shared so that its parties do not hold
  $\mathsf{ask}$ in one place, as a distributed key generation leaves it. Its parties would have to
  reconstruct $\mathsf{ask}$.
- **How well a spend is protected.** As the Sapling protocol protects it, and no better. The
  comparison in the section above is why. At or under the limit, a holder of the extended full
  viewing key who can find discrete logarithms meets the same conditions as the user. That is an
  accepted limitation. It holds for the notes of a witnessed key as well, in any statement at or
  under the limit.
- **What the limit can become.** Consensus sets the limit, and a soft fork can lower it, down to
  zero. So the facility is not a promise that a lone key's notes stay spendable.

So the advice to a user with a lone Sapling key is the same as before: move the funds to the
Ironwood pool while the Sapling protocol's Spend statement is still accepted, which has no limit.

## zcashd

This is from zcashd's source [\[zcashd\]](#ref-zcashd).

- **Release 2.0.0** made a Sapling key from a random spending key, as § 4.2.2 of the protocol
  specification derives it. It did not create Sapling addresses on mainnet.
- **Release 2.0.1** enabled Sapling on mainnet, with ZIP 32 keys at `m/32'/133'/k'` from the
  wallet's seed. So on mainnet the wallet's own Sapling keys have always been ZIP 32 keys.
- **From release 4.7.0** the seed is a mnemonic phrase, and a legacy Sapling key is at
  `m/32'/133'/0x7FFFFFFF'/k'`.
- **An export of the whole wallet**, by `z_exportwallet` or `dumpwallet`, has the seed. The wallet
  file has it too. Either gives the ZIP 32 derivation its witness.
- **`z_exportkey`** gives the extended spending key of one address, without the parent's key. It
  refuses a unified address.
- **A key that the wallet imported** stands alone in it.
- **A unified account** sends its Sapling change to an address of the account's internal key. The
  statement serves such a note with the account's own derivation of $\mathsf{ask}$.

## ZecWallet's full-node wallet

This is from the wallet's source at three of its tags, and from the notes of its 107 releases
[\[zecwallet\]](#ref-zecwallet).

- **Every key is zcashd's.** At each of those tags the wallet makes a Sapling address by
  `z_getnewaddress`, and exports and imports keys by `z_exportkey` and `z_importkey`. It does not
  generate a key itself. It has embedded a zcashd since release 0.3.0, of November 2018.
- **"Export All Private Keys" does not export the seed.** It lists the wallet's addresses and calls
  `z_exportkey` for each one. So the file that it saves has an extended spending key for each
  Sapling address, and each of those is a lone key.
- **"Backup wallet.dat" copies zcashd's wallet file**, which has the seed.
- **An imported key** is given to zcashd, where it stands alone.

## ZecWallet Lite

This is from the wallet's library, at the head of its master branch
[\[zecwallet-light-cli\]](#ref-zecwallet-light-cli). The application that uses the library was not
read.

- **The wallet's seed** is 32 random bytes, which a BIP 39 phrase of 24 words encodes. The seed for
  ZIP 32 is that phrase's BIP 39 seed, with an empty passphrase.
- **Each Sapling address** has its key at `m/32'/133'/k'`, so the phrase gives the ZIP 32 derivation
  its witness. The `seed` command shows the phrase, and the wallet file holds the seed.
- **The `export` command** gives the extended spending key of an address, and not the seed. A user
  who kept only that key has a lone key.
- **The `import` command** takes a spending key from elsewhere. The wallet file marks such a key as
  imported, and it stands alone.

## ZecPaperWallet

This is from the tool's source at five of its tags [\[zecpaperwallet\]](#ref-zecpaperwallet).

- **An ordinary paper wallet** has the key of each Sapling address at `m/32'/133'/k'`, from a seed
  of 32 random bytes. The JSON output, the PDF, and the web page each give the seed and the path
  beside the extended spending key. So a paper wallet that was kept whole holds a witnessed key.
- **A vanity address of release 0.4** has its key at `m/i`, a non-hardened child of a master key,
  for the first `i` that gives the prefix. The master key's seed is random, and it is not output.
  Release 0.4 was the latest release for two days in June 2019.
- **A vanity address from release 0.5 on** takes the key at `m/32'/133'/0'` from a random seed. It
  replaces that key's diversifier key by one that it makes from another seed, which is the seed
  that it searches for the prefix. It does not output either seed.

A vanity address's key is a lone key in both cases: the output is the address and the extended
spending key. A key from release 0.4 would not be served even with its parent's key, since the
statement's ZIP 32 step is a hardened one.

## YWallet

This is from the wallet's library, at the head of its master branch
[\[zcash-sync\]](#ref-zcash-sync). The repository has later work on other branches, which was not
read.

- **An account from a seed phrase** has its Sapling key at `m/32'/133'/a'`, for the account's index
  `a`. The account's backup holds the phrase and the index.
- **The backup also holds the account's extended spending key**, and the wallet gives that key out
  by itself too. A user who kept only that key has a lone key.
- **An account from a pasted extended spending key** does not have a seed, and its backup is that
  key.

## Zkool

This is from the wallet's source at the head of its main branch [\[zkool\]](#ref-zkool).

- **An account from a seed phrase** has its Sapling key at `m/32'/133'/a'`.
- **A pasted extended spending key** is accepted, and such an account does not have a seed.
- **An account of a Ledger device that ran the Zondax application** is restored from the device's
  recovery phrase, as the next section describes.

## Ledger devices

This is from the Zondax application for Ledger devices [\[ledger-zcash\]](#ref-ledger-zcash).

- **The application does not use the device's seed as ZIP 32's seed.** It derives an Ed25519 key
  from the device's seed at the fixed path `m/44'/133'/0'/0'/0'`, and takes 32 bytes of that key as
  the seed for ZIP 32.
- **A Sapling key is then at `m/32'/133'/a'`.** The application refuses an account index that is
  not hardened.

So the key is one hardened step below a parent, which is what the statement needs, and the parent's
key does not leave the device. The device's recovery phrase gives that key, by the same derivation
in software, and Zkool does that derivation. A proof for such a key therefore needs the recovery
phrase to be entered outside the device.

## FROST wallets

A FROST group signs with a key $\mathsf{ak}$ that comes out of a distributed key generation. The
group does not have a spending key that $\mathsf{ak}$ is derived from. The OrchardRecovery
statement and the IronwoodJoinSplit both derive $\mathsf{ak}$ from a spending key, so a group's key
is a lone key for both.

ZIP 2005 [\[ZIP-2005\]](#ref-zip2005) has a derivation for FROST groups, with
$\mathsf{use\_qsk}$ true. In that derivation $\mathsf{rivk}$ is hashed from a key $\mathsf{qk}$ that
the group's members hold, and ZIP 2005's Recovery Statement has a branch for such keys. The interim
protocol's statements, as their pages have them, do not have that branch.

[zcash/pqzcash#49](https://github.com/zcash/pqzcash/issues/49) lists the wallets that have released
FROST groups, and asks for the branch. The [answer
there](https://github.com/zcash/pqzcash/issues/49#issuecomment-7879162707) is that support for such
keys will probably not be in the interim protocol at first. Funds that are in a FROST group when
that protocol is deployed would then likely be frozen, and lost. The same goes for funds that are in
one if the Ironwood pool has to be frozen in an emergency. So the recommendation is to move funds
out of FROST groups now, to an ordinary Ironwood account or to a post-quantum transparent address,
and not to deploy FROST any further. The Zcash Foundation recommends the same
[\[zf-frost\]](#ref-zf-frost).

The wallets are these, with one library. Of the wallets, only Zkool's source was read for this page
[\[zkool\]](#ref-zkool). The rest is as that issue and
[zcash/zips#1459](https://github.com/zcash/zips/pull/1459) report it.

- **Zkool.** In the two earlier versions of its key generation, a group takes $\mathsf{nk}$ and
  $\mathsf{rivk}$ from an account's spending key, and only $\mathsf{ak}$ is the group's. Zkool's
  documentation says that notes at such an address are not quantum recoverable. Since release
  6.35.0, of October 2026, a new group has the $\mathsf{use\_qsk}$ derivation, and the wallet offers
  an older group an upgrade.
- **frost-zec and OpenPGP Wallet** have the $\mathsf{use\_qsk}$ derivation, OpenPGP Wallet since
  release 2.16.0, of November 2026.
- **Zafe** has the $\mathsf{use\_qsk}$ derivation in its mainnet builds.
- **Konclave** is a FROST vault that signs spends of the Ironwood pool on mainnet. Its developer
  reports that its vaults do not have keys of the $\mathsf{use\_qsk}$ derivation. Since release
  0.27.3, of December 2026, the app does not create a new vault or join one.
- **Vultisig's library** [\[frost-zcash\]](#ref-frost-zcash) is for Sapling keys. It is reported to
  be an experimental prototype that was not used in any wallet. Its distributed key generation makes
  $\mathsf{ask}$ a shared secret and takes the key's other parts at random. So a key from it would
  be a lone key, with parties that do not hold $\mathsf{ask}$ in one place.

A lone key of the Orchard pool or the Ironwood pool cannot be recovered by another route. The
statements need the keys derived from a spending key, since Orchard's $\mathsf{Commit^{ivk}}$ does
not bind them against a discrete-logarithm-breaking adversary, as the
[OrchardRecovery page](statement-orchard-recovery.md#why-each-condition-is-there) explains.

## Notes sent out of band

The SaplingRecovery and OrchardRecovery statements take a note from its ciphertext on the chain,
which is the ciphertext to the note's recipient. They do not use the outgoing ciphertext. A wallet
can also be given a note in another way, with a ciphertext on the chain that does not encrypt the
note to the recipient's key. The earlier protocols could spend such a note, since their statements
do not read a ciphertext. The recovery statements cannot, whatever the key is. This page does not
survey which wallets were given notes in that way.

## Recovery tools and the interchange format

Three projects read old wallets. What they accept shows which kinds of backup users are known to
hold.

- **Argos** is a recovery tool, and it does not make keys [\[argos\]](#ref-argos). It accepts a
  seed phrase of ZecWallet Lite, a ZecWallet Lite wallet file, a zcashd wallet file, and a Sapling
  extended spending key as a string. Its documentation says of the last kind that the string is the
  whole of what such a user has. It names `z_exportkey`, zcashd's wallet tool, and a paper backup
  as the places that such a string comes from.
- **ZeWIF** is an interchange format for wallet data [\[zewif\]](#ref-zewif). By its README, it
  keeps seeds in a secret store. For each key it records where the key came from. A derived key has
  the fingerprint of its seed and its ZIP 32 derivation, and an imported key is marked as imported.
  So a witnessed key stays a witnessed key when a wallet is moved through the format with its secret
  store, and an imported key stays marked as imported. A companion project converts a zcashd wallet
  file to the format [\[zewif-zcashd\]](#ref-zewif-zcashd).
- **ZExCavator** recovers funds from ZecWallet Lite wallet files, and builds on ZeWIF
  [\[zexcavator\]](#ref-zexcavator).

## What is not read

- YWallet's later branches.
- The applications of YWallet and of ZecWallet Lite, as distinct from their libraries.
- The zcashd that ZecWallet embeds, which is a build of the wallet's author. Whether its wallet code
  is zcashd's own was not checked.
- The sources of the FROST wallets other than Zkool's.
- The sources of ZeWIF and of ZExCavator, beyond their READMEs.
- Every wallet that this page does not name.

How much a holder of a lone Sapling key can spend depends on the policy for the limit, which is
open, as the [SaplingRecovery page](statement-sapling-recovery.md#what-is-not-settled) says.

## References

- <a id="ref-zcash"></a>[Zcash] Daira-Emma Hopwood, Sean Bowe, Taylor Hornby, Nathan Wilcox. Zcash
  Protocol Specification. <https://zips.z.cash/protocol/protocol.pdf>
- <a id="ref-zip32"></a>[ZIP-32] Jack Grigg, Daira-Emma Hopwood. ZIP 32: Shielded Hierarchical
  Deterministic Wallets. <https://zips.z.cash/zip-0032>
- <a id="ref-zip2005"></a>[ZIP-2005] Daira-Emma Hopwood, Jack Grigg. ZIP 2005: Ironwood Quantum
  Recoverability. <https://zips.z.cash/zip-2005>
- <a id="ref-zecwallet-light-cli"></a>[zecwallet-light-cli] adityapk00/zecwallet-light-cli, at a
  revision of September 2022.
  <https://github.com/adityapk00/zecwallet-light-cli/tree/fd5d11f0f28e0f1628ea8fdad0cce16d50e6bb98>
- <a id="ref-zcashd"></a>[zcashd] zcash/zcash, at its tags v2.0.0, v2.0.1, v4.7.0, and v6.20.0.
  <https://github.com/zcash/zcash/tree/v6.20.0>
- <a id="ref-zecwallet"></a>[zecwallet] ZcashFoundation/zecwallet, at its tags v0.2.7, v0.3.0, and
  0.7.9. <https://github.com/ZcashFoundation/zecwallet/tree/0.7.9>
- <a id="ref-zecpaperwallet"></a>[zecpaperwallet] adityapk00/zecpaperwallet, at its tags 0.1, 0.4,
  0.5, 0.6, and v1.2. <https://github.com/adityapk00/zecpaperwallet/tree/v1.2>
- <a id="ref-zcash-sync"></a>[zcash-sync] hhanh00/zcash-sync, at a revision of March 2023.
  <https://github.com/hhanh00/zcash-sync/tree/d91b60309b9b414ad5359ae3da4407b8abe234df>
- <a id="ref-zkool"></a>[zkool] hhanh00/zkool2, at a revision of December 2026.
  <https://github.com/hhanh00/zkool2/tree/f90193b58fdf5e4b8f0e3dd4be2f931fa865fddf>
- <a id="ref-ledger-zcash"></a>[ledger-zcash] Zondax/ledger-zcash, at a revision of February 2025.
  <https://github.com/Zondax/ledger-zcash/tree/d8c549c55a2f9c8e13ae50eca3212301034c142d>
- <a id="ref-frost-zcash"></a>[frost-zcash] vultisig/frost-zcash, at a revision of March 2026.
  <https://github.com/vultisig/frost-zcash/tree/f873ddbaf340edf09ce222944d60dc712bbea39e>
- <a id="ref-argos"></a>[argos] sovright/argos, at a revision of December 2026.
  <https://github.com/sovright/argos/tree/eed625cf4674a667bcffc1c680ca2dde870ec518>
- <a id="ref-zewif"></a>[zewif] zcash/zewif, at a revision of July 2026.
  <https://github.com/zcash/zewif/tree/e669634a816a19871a48af1f54bc31be8dc14fb7>
- <a id="ref-zewif-zcashd"></a>[zewif-zcashd] zcash/zewif-zcashd, at a revision of December 2026.
  <https://github.com/zcash/zewif-zcashd/tree/d9df0320a1180ee2e58cf8b5b37d5d955e31534b>
- <a id="ref-zexcavator"></a>[zexcavator] zingolabs/zexcavator, at a revision of October 2025.
  <https://github.com/zingolabs/zexcavator/tree/9912ac9ffe76961b922e923b690ba3cd17d139a9>
- <a id="ref-zf-frost"></a>[zf-frost] Zcash Foundation, December 2026. FROST on Zcash: Stop New
  Deployments and Move Funds Out of FROST
  Multisigs. <https://zfnd.org/frost-on-zcash-stop-new-deployments-and-move-funds-out-of-frost-multisigs/>
