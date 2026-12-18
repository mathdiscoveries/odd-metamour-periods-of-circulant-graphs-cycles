# Odd Metamour Periods of Connected Labelled Circulant Graphs

Standalone Lean 4 + Mathlib (`v4.35.0`) formalization classifying all connected labelled circulant graphs on `ZMod p` (`p ≥ 3`, prime or composite) that return to themselves on the fixed vertex set after an odd minimal period `k ≥ 3` under the metamour (2-distance) graph operator.

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof. An automated statement-fidelity assessment recorded in `OddCirculant/fidelity.json` maps 1 of 1 compared theorem and 3 of 3 specification definitions against the informal claims.

## Summary of Formally Checked Results

`Challenge.lean` states the self-contained specification (with the single expected Palomar Comparator `sorry` placeholder). `Solution.lean` and the `OddCirculant` library prove `OddCirculant.classification` unconditionally for all `p ≥ 3` with zero `sorry`, zero `native_decide`, and standard Lean 4 axioms only (`propext`, `Classical.choice`, `Quot.sound`):

| Compared theorem | Module | Mathematical content |
|---|---|---|
| `OddCirculant.classification` | `OddCirculant/Proof.lean` | For every `p ≥ 3`, symmetric connection set `S ⊆ ZMod p \ {0}` with `Cay(ZMod p, S)` connected, and `k : ℕ`: `Cay(ZMod p, S)` has exact odd minimal period `k ≥ 3` under `metamourGraph` if and only if either `p` is odd, `S = {d, -d}` for a unit `d`, and `k` is the signed doubling order `μ(p)` (`IsLeast (signedDoublingSet p) k`) with `k` odd and `k ≥ 3`, or `p = 11`, `S = {d, -d, 2d, -2d}` for a unit `d`, and `k = 5`. |

## Package Layout

- `Challenge.lean` — Palomar Comparator specification (`metamourGraph`, `signedDoublingSet`, `OddCirculant.Sym`, and `OddCirculant.classification`).
- `Solution.lean` — Palomar Comparator solution re-exporting `OddCirculant`.
- `OddCirculant.lean` — Root library module importing `OddCirculant.Defs` and `OddCirculant.Proof`.
- `OddCirculant/Defs.lean` — Specification definitions verbatim as in `Challenge.lean`.
- `OddCirculant/Proof.lean` — Complete unconditional proof for all `p ≥ 3`, including self-contained proofs of the finite Kneser sumset theorem (`OddCirculant.kneser`) and sumset-atom structure theorem (`OddCirculant.Atoms.structure_of_self`).
- `OddCirculant/Sanity.lean` — Affirmative and negative definition checks for `metamourGraph`, `signedDoublingSet`, and `OddCirculant.Sym`, plus a canonical hypothesis-satisfiability witness (`classification_nonvacuous`) and branch checks at `p = 7`, `p = 11`, and `p = 6`.
- `OddCirculant/Verify.lean` — `#print axioms` audit covering all 200 explicitly listed public theorems of `OddCirculant`.
- `OddCirculant/BARRIERS.md` — Formalization scope and boundaries.

## Prior Work and Related Work

- **W. Q. Erickson, D. Herden, J. Meddaugh, M. R. Sepanski, M. Minyard, and K. Rosengartner (2024)**, *Limits and Periodicity of Metamour 2-Distance Graphs* (`arXiv:2409.02306`): studies periodicity and limit periods of the metamour (2-distance) graph operator, proves odd cycles `C_n` (`n ≥ 5`) have metamour period `μ(n)`, classifies connected period-3 graphs (`C_7` and `C_9`), and conjectures finiteness at each odd metamour period.
- **M. Kang (2026)**, *Finiteness at each odd metamour period*, Zenodo (`doi:10.5281/zenodo.24453773`, 2026-11-22; paper PDF read in full): proves that for each odd `k`, only finitely many finite connected labelled graphs return to themselves after `k` metamour steps (implying finiteness for circulants at each odd period `k`), while explicitly placing structural classification at other odd periods beyond its scope (§6) and not treating the squared 11-cycle or circulant classification.
- **G. Demo, D. Lund, and O. Al-saadi (2026)**, *On the Periodicity of k-distance Graphs* (`arXiv:2606.25493`, 2026-06-24; paper PDF read in full): distinguishes strong periodicity (up to isomorphism) from weak periodicity (label-preserving return, Definition 1), shows the cycle `C_{k^p+1}` has weak period `p` under the `k`-distance operator (`C_{2^p+1}` at `k = 2`, Theorem 1), constructs strong periods of every size for `k > 2` (Theorem 2), and does not classify circulants.
- **M. DeVos (2013)**, *A short proof of Kneser's addition theorem for abelian groups* (`arXiv:1303.3539`): background reference for the induction structure of Kneser's finite sumset inequality (proved self-contained in `OddCirculant/Proof.lean` as `OddCirculant.kneser`).
- **M. Kneser (1953)**, *Abschätzung der asymptotischen Dichte von Summenmengen*, *Math. Z.* 58, 459–484 (`doi:10.1007/BF01174162`): original historical source of Kneser's addition theorem for abelian groups.
- **Y. O. Hamidoune (2008)**, *Some additive applications of the isoperimetric approach*, *Ann. Inst. Fourier (Grenoble)* 58 (6), 2007–2036 (`doi:10.5802/aif.2404`): general background reference for the isoperimetric 2-atom method in inverse additive combinatorics (the finite-group 2-atom rigidity used here is proved self-contained in `OddCirculant/Proof.lean`).
- **E. Gaar and D. Krenn (2023)**, *A characterization of graphs with regular distance-2 graphs*, *Discrete Appl. Math.* 324, 181–218 (`doi:10.1016/j.dam.2022.09.020`): background reference introducing the "metamour graph" terminology for the 2-distance graph and studying graphs with regular 2-distance graphs.
- **A. Azimi and M. Farrokhi Derakhshandeh Ghouchan (2017)**, *Self 2-distance graphs*, *Canad. Math. Bull.* 60 (1), 26–42 (`doi:10.4153/CMB-2016-071-6`): background reference on graphs isomorphic to their own 2-distance graph.
- **B. Zelinka (2000)**, *A note on periodicity of the 2-distance operator*, *Discuss. Math. Graph Theory* 20 (2), 267–269 (`doi:10.7151/dmgt.1125`): background reference initiating periodicity questions for the 2-distance graph operator.

## Build and Verify

```bash
lake build OddCirculant Challenge Solution OddCirculant.Sanity OddCirculant.Verify
```

Axiom verification (`OddCirculant/Verify.lean`) and definition/hypothesis checks (`OddCirculant/Sanity.lean`) confirm zero `sorry` outside `Challenge.lean`, zero `native_decide`, and standard Lean 4 axioms only across the 200 explicitly listed declarations of `OddCirculant` (excluding the 16 calibration checks in `OddCirculant/Sanity.lean`).

## License

Apache-2.0 (`LICENSE`).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
