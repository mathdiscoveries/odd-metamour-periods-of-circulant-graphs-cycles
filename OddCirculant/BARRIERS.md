# Formalization Scope and Barriers (`OddCirculant`)

## Formalized Claims

- **1 of 1 compared theorem** in `Challenge.lean`, `Solution.lean`, and `comparator.json` (`OddCirculant.classification`): unconditionally classifies all connected labelled circulant graphs on `ZMod p` (`p ≥ 3`, covering both prime and composite orders) whose minimal period under the metamour (2-distance) graph operator `metamourGraph` is an odd integer `k ≥ 3`. Such a graph has odd minimal period `k ≥ 3` if and only if either `p` is odd, `S = {d, -d}` for a unit `d ∈ ZMod p`, and `k` is the signed doubling order `μ(p)` (`IsLeast (signedDoublingSet p) k`) with `k` odd and `k ≥ 3`, or `p = 11`, `S = {d, -d, 2d, -2d}` for a unit `d ∈ ZMod 11`, and `k = 5`.
- **Self-contained pure-kernel proof:** `Solution.lean` and `OddCirculant/*.lean` compile under Lean 4 + Mathlib (`v4.35.0`) with zero `sorry` outside `Challenge.lean` (which intentionally holds the Palomar Comparator `sorry` placeholder), zero `native_decide`, zero custom axioms, and standard axioms `[propext, Classical.choice, Quot.sound]` only across all 200 explicitly listed public theorems in `OddCirculant/Verify.lean` (including the self-contained finite Kneser sumset inequality `OddCirculant.kneser` and sumset-atom structure theorem `OddCirculant.Atoms.structure_of_self`).
- **Exact statement preservation (`Iff.rfl`):** `OddMetamourPeriodsOfCirculantGraphsCycles.metamourGraph`, `OddMetamourPeriodsOfCirculantGraphsCycles.signedDoublingSet`, `OddCirculant.Sym`, and the type signature of `OddCirculant.classification` match the archived standalone intake proof (`Circulant.lean`, `sha256: ce62343ca013cedb3f3cfe17237d47b64aaceb2f6fe1768db3ce72bed6d0216a`) identically, requiring no statement refactor or translation bridge.

## External Hypotheses and Unformalized Main Claims

- **External hypotheses in `Challenge.lean`:** 0.
- **Unformalized main claims:** 0 (every main theorem claimed by this Lean package is formalized and compared).

## Scope Notes

1. **Labelled graph equality on `ZMod p`:** Periodicity is defined as exact equality `metamourGraph^[k] G = G` on the fixed labelled vertex set `ZMod p` (not up to graph isomorphism), matching the formalization's `Function.minimalPeriod`.
2. **All cyclic orders `p ≥ 3`:** No primality hypothesis is assumed on `p`; both prime and composite orders `p ≥ 3` are covered unconditionally. Even periods `k`, fixed points (`k = 1`), disconnected circulants, and non-circulant graphs lie outside the scope of `OddCirculant.classification`.
3. **Related work:**
   - **W. Q. Erickson, D. Herden, J. Meddaugh, M. R. Sepanski, M. Minyard, and K. Rosengartner (2024)**, *Limits and Periodicity of Metamour 2-Distance Graphs* (`arXiv:2409.02306`, read in full): introduces the signed doubling order `μ(n)` for odd cycles (Definition 5.1 and Theorem 5.2), classifies connected period-3 graphs (`C_7` and `C_9`, Theorem 7.5), and conjectures finiteness at each odd metamour period (Conjecture 7.7).
   - **M. DeVos (2013)**, *A short proof of Kneser's addition theorem for abelian groups* (`arXiv:1303.3539`, read in full): short intersection-union proof adapted for the self-contained formalization `OddCirculant.kneser` in `OddCirculant/Proof.lean`.
   - **M. Kang (2026)**, *Finiteness at each odd metamour period* (Zenodo, 2026-11-22, `doi:10.5281/zenodo.24453773`; paper PDF `sha256: e631c98abfa60d17429de5153ef53bf571adeb1c19c070ff3d88dcce24e6790a`, read in full on 2026-12-15): proves that every fixed odd metamour period admits only finitely many finite connected labelled graphs (implying finitely many circulants of each odd period `k`), while explicitly placing structural classification at other odd periods beyond its scope (§6) and not addressing the squared 11-cycle or circulant classification.
   - **Background consultation depths:** M. Kneser (1953, `doi:10.1007/BF01174162`, zbMATH record consulted; theorem statement via DeVos) for the original abelian sumset theorem, and Y. O. Hamidoune (2008, `doi:10.5802/aif.2404`, open-access journal PDF read in full; Theorems 4.3 and 8.3) for the isoperimetric 2-atom method (the finite-group 2-atom rigidity used here is proved self-contained in `OddCirculant/Proof.lean`). Additional background references (Gaar–Krenn 2023 and Azimi–Farrokhi 2017, read in full; Demo–Lund–Al-saadi 2026, `arXiv:2606.25493`, read in full; Zelinka 2000, zbMATH review) are listed in `README.md` and `formalization.yaml`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
