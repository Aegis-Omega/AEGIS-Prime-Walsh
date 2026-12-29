/-
Copyright 2026 AEGIS Ω contributors. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import AegisRobust.Forms
public import AegisRobust.Gram

public section

namespace AegisSubmission
open AegisOmega.KernelMean.Packet.Dyadic

/-- After erasure, one capped law is exact at the chosen anchor for a target in the box.
It tracks all subsequent arithmetic and normalized Walsh readings at the same tolerance. -/
theorem h64_fixed.{u} {ε t : ℝ} (he : 0 < ε) (ht : 0 < t) :
    OnOneCell.{u} ε baguaLevel fun _ r U S =>
      ∃ T : Finset ℕ, DensePart (1/20000) T S ∧ Controlled r t T ∧
        Dispersed ε (49/100) (1/7100000) baguaLevel r U T ∧ FixedAverages ε t r U T := by
  exact AegisOmega.KernelMean.Packet.Dyadic.h64_fixed.{u} he ht

/-- A separate positive mixture of at most 65 surviving primes gives the exact zero vector. -/
theorem h64_balance.{u} {ε : ℝ} (he : 0 < ε) :
    OnOneCell.{u} ε baguaLevel fun _ r U S =>
      ∀ F : Finset ℕ, (F.card:ℝ) ≤ (49/100)*(fullWindow ε U).card →
      ∀ p : ℕ → Fin 64 → CellPick r,
        PositiveMix (S \ F) (actualRead baguaLevel r p) 0 := by
  exact AegisOmega.KernelMean.Packet.Dyadic.h64_balance.{u} he

/-- The least constant controlling the row norm by the largest divisor sum is 567. -/
theorem bagua_optimal (A : ℝ) : RowTax baguaLevel A ↔ 567 ≤ A := by
  exact AegisOmega.KernelMean.Packet.Dyadic.bagua_optimal A

/-- The best squared-norm constant for the totient-weighted Gram form is 931840. -/
theorem bagua_gram_optimal (A : ℝ) :
    (∀ w : Fin 64 → ℝ, (rowSize w)^2 ≤ A * rowForm (levelGram baguaLevel) w) ↔
    931840 ≤ A := by
  exact AegisOmega.KernelMean.Packet.Dyadic.bagua_gram_optimal A

/-- Every nonempty list of distinct effective levels admits a positive margin for
any fixed deletion fraction strictly between zero and one half. -/
theorem many_centres.{u} {m : ℕ} {ε c : ℝ} {l : Fin m → ℕ} [∀ i, NeZero (l i)] (he : 0 < ε) (hm : 0 < m) (hl : SeparatesLevels l)
    (hc : 0 < c) (hc' : c < 1/2) :
    ∃ t : ℝ, 0 < t ∧ OnOneCell.{u} ε l fun _ r U S =>
      RowWins ε c l r U S (fun w => t*rowSize w) ∧ Resilient ε c t l r U S := by
  exact AegisOmega.KernelMean.Packet.Dyadic.many_centres.{u} he hm hl hc hc'

end AegisSubmission
