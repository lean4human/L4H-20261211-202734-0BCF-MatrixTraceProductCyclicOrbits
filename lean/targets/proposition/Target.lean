import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (R : Type*) [CommRing R] [Finite R] (n m : ℕ) (h : R), 0 < n →
    let M := Matrix (Fin m) (Fin m) R
    letI : Fintype R := Fintype.ofFinite R
    letI : DecidableEq R := Classical.decEq R
    letI : Fintype M := Fintype.ofEquiv (Fin m → Fin m → R) (Equiv.refl M)
    letI : DecidableEq M := Classical.decEq M
    let X := { word : List M // word.length = n ∧ Matrix.trace word.prod = h }
    let Orbit := Quot (fun a b : X => ∃ k : Fin n, b.val = a.val.rotate (n - k.val))
    let transition : Matrix M M ℕ :=
      fun B C => Nat.card { A : M // B * A = C }
    n * Nat.card Orbit =
      Finset.sum n.divisors (fun d =>
        d.totient * Finset.sum (Finset.univ : Finset M) (fun B =>
          if Matrix.trace (B ^ d) = h then (transition ^ (n / d)) 1 B else 0))
