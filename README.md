# The octopus inequality in Lean

[![CI](https://github.com/fractologist/octopus-inequality/actions/workflows/ci.yml/badge.svg)](https://github.com/fractologist/octopus-inequality/actions/workflows/ci.yml)

A complete Lean 4 proof of the octopus inequality of Caputo, Liggett, and Richthammer (*Proof of Aldous' spectral gap conjecture*, J. Amer. Math. Soc. 23 (2010), Theorem 2.3). The project depends only on Mathlib (v4.36.0). The proof uses only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Statement

Let W be a finite set and let x be a point of W. Let c_y ≥ 0 be weights whose sum over y ≠ x is positive. For f : Perm W → ℝ let

  E_yz(f) = Σ_σ (f(σ ∘ (y z)) − f(σ))².

Then

  (Σ_{y≠x} c_y)⁻¹ · Σ_{{y,z}, y,z ≠ x} c_y c_z E_yz(f) ≤ Σ_{y≠x} c_y E_xy(f).

In Lean this is `Octopus.octopus`. The Lean statement writes the sum over unordered pairs as half of the sum over ordered pairs. `Octopus.octopusInequality` proves the same statement as one proposition, `Octopus.OctopusInequality`.

## Proof

The proof adapts that of Cesi (*A few remarks on the octopus inequality and Aldous' spectral gap conjecture*, arXiv 1310.6156). An exact identity with integer coefficients replaces his use of characters.

Indices run over the points other than x. Let τ_ij be the transposition of i and j, acting on functions by right translation, with τ_ii = 1. Put d_ij = (1 − τ_ix) + (1 − τ_jx) − (1 − τ_ij), and let c_ij be 2 if i = j and 1 otherwise. Let w_i be the weights.

1. After multiplication by the sum of the weights, the inequality says that U = Σ w_i w_j ⟨f, d_ij f⟩ ≥ 0.
2. Let T_ijkl = 2 c_ij d_kl − d_ij d_kl, and let Q_ijkl be the sum of T over the six ordered ways to split i, j, k, l into two pairs.
3. For all i, j, k, l, also when some of them coincide, Q is symmetric and Q² = 24 Q. Hence 24 ⟨f, Q f⟩ = |Q f|² ≥ 0.
4. Relabeling the fourfold sum gives 0 ≤ Σ w_i w_j w_k w_l ⟨f, T_ijkl f⟩ = 2 (Σ w_i w_j c_ij) U − |Σ w_i w_j d_ij f|². The factor Σ w_i w_j c_ij is positive, so U ≥ 0.

The identity in step 3 is a finite computation with permutations of five points, which the Lean kernel carries out. It is then transferred to every set W.

## A second proof without the five-point computation

`Octopus.Short.octopus` proves the same inequality (`checks/ShortCheck.lean` compares the two statements). It keeps the strategy of steps 1, 2, and 4, and uses the sum Q of T as above, but it replaces the identity in step 3 by an argument with cosets. It uses neither characters nor a computation in a finite group algebra.

For four points i, j, k, l, let N be the sum of the Klein four-group on them, and let p = 3 N − A, where A is the sum of the alternating group on them.

1. Q = 0 if the legs take at most two values; Q = 2 p(i, k, l, x) for the legs i, i, k, l; and, for distinct legs, Q is the sum of p over the four-point subsets of {i, j, k, l, x} that contain x, minus p(i, j, k, l). These identities follow from the relations between transpositions.
2. p = N (τ_ij − τ_ik)², and N commutes with τ_ij and τ_ik. Since N² = 4 N, 4 ⟨f, p f⟩ = |N (τ_ij − τ_ik) f|² ≥ 0.
3. Since τ_ij τ_kl N = N, also τ_ij N = τ_kl N. Therefore the terms of Q that move x cancel in the product Q N, and Q N = 0 for distinct legs.
4. Let g = (4 − N) f. Then 16 ⟨f, Q f⟩ = ⟨g, Q g⟩, and p(i, j, k, l) g = 0. By step 1, ⟨g, Q g⟩ is a sum of four terms ⟨g, p g⟩ ≥ 0.

An identity equivalent to the resulting expansion appears in *Universal Plücker positivity and the Octopus inequality* (arXiv 2609.03746), where it is proved by Plücker relations and branching rules.

Two papers contain this proof, the cases of equality, and the size of the difference on irreducible representations. Their results are the same, with the same names. `paper/octopus-research.pdf` is the research paper. `paper/octopus-exposition.pdf` is an exposition for readers without a background in representation theory. If you change a statement in one, change it in the other.

## Files

| File | Content |
|---|---|
| `Octopus/Finite.lean` | exact computation with maps of five points; the identity Q² = 24 Q there (`certificate`) |
| `Octopus/Algebra.lean` | the identity in the group algebra of every symmetric group (`Q_sq`) |
| `Octopus/Main.lean` | the action on functions, positivity (`Q_nonneg`), relabeling (`S4_six`), and the theorem (`octopus`) |
| `Octopus/Short/Basic.lean` | second proof: definitions, and the relations between transpositions |
| `Octopus/Short/Table.lean` | second proof: the value of Q for all legs |
| `Octopus/Short/Uniform.lean` | one formula for Q that holds for all legs, distinct or not (`Q_eq`) |
| `Octopus/Short/Closed.lean` | the closed form of 2 K D − D² (`closed_form`), and its consequences for eigenvalues and for p f = 0 |
| `Octopus/Short/Klein.lean` | second proof: the Klein four-group, p = N (τ_ij − τ_ik)², and Q N = 0 |
| `Octopus/Short/Action.lean` | second proof: the action on functions, and relabeling |
| `Octopus/Short/Main.lean` | second proof: positivity, and the theorem (`Short.octopus`) |
| `Octopus/Short/Equality.lean` | equality holds if and only if D f = 0; bounds for the difference; for positive weights, the condition p f = 0 |
| `Octopus/Short/Rep.lean` | D in an arbitrary representation: the trace, equal weights, and a comparison with equal weights |
| `Octopus/Short/Hook.lean` | D = 2 ε_v ι_v and D² = 2 K D on the exterior algebra, and equality on hooks (`octopus_eq_iff_hook`) |
| `Octopus/Short/HookDim.lean` | the kernel, the image, and the multiplicities of D on the exterior powers (hooks) |
| `Octopus/Short/Count.lean` | the number of permutations that avoid the patterns 4213, 4231, 4312, and 4321 is at most C(2n − 2, n − 1) |
| `Octopus/Short/Straighten.lean` | straightening: the functions with p f = 0 are determined by their values at these permutations |
| `Octopus/Short/Fock.lean` | products of an orthonormal family in the exterior algebra, and operators in the span of the permutations |
| `Octopus/Short/Cases.lean` | all cases of equality (`equality_cases`), and the dimension C(2n − 3, n − 2) (`finrank_equality`) |
| `Octopus/Short/Explicit.lean` | the cases of equality in terms of antisymmetric functions that are harmonic at x (`equality_cases_explicit`) |
| `checks/ShortCheck.lean` | compares the two statements, and prints the axioms of the second proof |
| `checks/AxiomCheck.lean` | prints the axioms used |
| `checks/axioms.sh` | runs both checks, and fails if an axiom other than the three standard ones is used |
| `.github/workflows/ci.yml` | on GitHub, builds the library and runs `checks/axioms.sh` for each push to `main` and each pull request |

## Commands

```powershell
lake exe cache get
```

```powershell
lake build
```

```powershell
lake env lean checks/AxiomCheck.lean
```

```powershell
lake env lean checks/ShortCheck.lean
```

## Authorship and license

The Lean files and this text were written by Claude for Joe P. Chen. The Lean files are released under the [Apache License 2.0](LICENSE).
