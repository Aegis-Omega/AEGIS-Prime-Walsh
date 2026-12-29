/-
Copyright 2026 The Formal Conjectures Authors.
Selected and regrouped for AEGIS Ω. Licensed under the Apache License, Version 2.0.
This selection preserves the credits and licenses in NOTICE and LICENSE.
-/
module
public import AegisRobust.Mixtures

/-! Totient-weighted Gram form and its extremizer. -/

@[expose] public section

/- AegisSieveFormFibresPhiV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 760000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {l : Fin m → ℕ} {w : Fin m → ℝ}
variable {N : ℕ} {a : Fin m → ZMod M} {u : ℕ → ℝ} {J : Finset ℕ} {b f g h : ℝ}
open ArithmeticFunction

def levelPhi : ArithmeticFunction ℝ := ⟨fun n => ((2*n).totient:ℝ),by simp⟩

lemma levelPhi_eq (n : ℕ) : levelPhi n = ((2*n).totient:ℝ) := rfl

lemma levelPhi_odd (hp : Nat.Coprime 2 p) : levelPhi p = (p.totient:ℝ) := by
  rw [levelPhi_eq,Nat.totient_mul hp,Nat.totient_prime Nat.prime_two]
  simp

lemma levelPhi_mul : IsMultiplicative levelPhi := by
  refine ⟨by rw [levelPhi_eq,mul_one,Nat.totient_prime Nat.prime_two];norm_num,?_⟩
  have hf (a b : ℕ) (ha : Nat.Coprime a b) (hb : Nat.Coprime 2 b) :
      levelPhi (a*b) = levelPhi a * levelPhi b := by
    rw [levelPhi_odd hb,levelPhi_eq,levelPhi_eq,←mul_assoc,Nat.totient_mul (hb.mul_left ha),
      Nat.cast_mul]
  intro a b hab
  by_cases hb : Nat.Coprime 2 b
  · exact hf _ _ hab hb
  have ha : Nat.Coprime 2 a := by
    rw [Nat.prime_two.coprime_iff_not_dvd] at hb ⊢
    intro had
    exact Nat.prime_two.not_dvd_one (hab ▸ Nat.dvd_gcd had (not_not.mp hb) : 2 ∣ 1)
  rw [mul_comm a b,hf _ _ hab.symm ha,mul_comm]

lemma levelPhi_two (n : ℕ) : levelPhi (2^n) = 2^n := by
  rw [levelPhi_eq,←pow_succ',Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos _)]
  simp

def cellWeight : ArithmeticFunction ℝ := levelPhi * (moebius : ArithmeticFunction ℝ)

theorem cellWeight_mul : IsMultiplicative cellWeight :=
  levelPhi_mul.mul isMultiplicative_moebius.intCast

theorem cellWeight_total (n : ℕ) : ∑ d ∈ n.divisors, cellWeight d = levelPhi n := by
  rw [←coe_mul_zeta_apply,cellWeight,mul_assoc,coe_moebius_mul_coe_zeta,mul_one]

theorem cellWeight_power (hp : p.Prime) (k : ℕ) :
    cellWeight (p^(k+1)) = levelPhi (p^(k+1)) - levelPhi (p^k) := by
  rw [←cellWeight_total,←cellWeight_total,Nat.sum_divisors_prime_pow hp,
    Nat.sum_divisors_prime_pow hp,sum_range_succ,add_sub_cancel_left]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormWeightsV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 760000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {l : Fin m → ℕ} {w : Fin m → ℝ}
variable {N : ℕ} {a : Fin m → ZMod M} {u : ℕ → ℝ} {J : Finset ℕ} {b f g h : ℝ}
open ArithmeticFunction

lemma cellWeight_two (n : ℕ) : cellWeight (2^(n+1)) = 2^n := by
  rw [cellWeight_power Nat.prime_two,levelPhi_two,levelPhi_two,pow_succ]
  ring

lemma levelPhi_odd_power (hp : p.Prime) (h : 2 < p) (k : ℕ) :
    levelPhi (p^(k+1)) = (p:ℝ)^k * (p-1:ℝ) := by
  have hh : Nat.Coprime 2 p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) h)).symm
  rw [levelPhi_odd (hh.pow_right _),Nat.totient_prime_pow hp (Nat.succ_pos _),
    Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p)]
  simp

lemma cellWeight_odd (hp : p.Prime) (h : 2 < p) : cellWeight p = (p:ℝ)-2 := by
  have hh := cellWeight_power hp 0
  rw [levelPhi_odd_power hp h,pow_zero,pow_zero,levelPhi_mul.map_one,zero_add,pow_one] at hh
  linarith

lemma cellWeight_pos (hn : 0 < n) : 0 < cellWeight n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => rw [cellWeight_mul.map_one];norm_num
  | coprime a b ha hb hab ih jh =>
    rw [cellWeight_mul.map_mul_of_coprime hab]
    exact mul_pos (ih (by omega)) (jh (by omega))
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      rcases hp.two_le.eq_or_lt with he|hh
      · subst p
        rw [cellWeight_two];positivity
      have hp' : (2:ℝ) < p := by exact_mod_cast hh
      cases k with
      | zero => rw [pow_one,cellWeight_odd hp hh];linarith
      | succ k =>
        rw [cellWeight_power hp,levelPhi_odd_power hp hh,levelPhi_odd_power hp hh,pow_succ]
        have hx : 0 < (p:ℝ)^k*((p:ℝ)-1)^2 :=
          mul_pos (by positivity) (sq_pos_of_pos (by linarith))
        linarith only [hx]

def normCost : ArithmeticFunction ℝ :=
  (((unitCost:ArithmeticFunction ℝ).pmul unitCost).pdiv cellWeight)*zeta

lemma unitCost_mul : IsMultiplicative unitCost :=
  (isMultiplicative_moebius.pmul isMultiplicative_moebius).mul isMultiplicative_zeta.natCast

lemma normCost_mul : IsMultiplicative normCost :=
  ((unitCost_mul.intCast.pmul unitCost_mul.intCast).pdiv cellWeight_mul).mul isMultiplicative_zeta.natCast

lemma normCost_eq (n : ℕ) :
    normCost n = ∑ d ∈ n.divisors, (unitCost d:ℝ)^2 / cellWeight d := by
  simp only [normCost,coe_mul_zeta_apply,pdiv_apply,pmul_apply,intCoe_apply,sq]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormTotalV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 760000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {l : Fin m → ℕ} {w : Fin m → ℝ}
variable {N : ℕ} {a : Fin m → ZMod M} {u : ℕ → ℝ} {J : Finset ℕ} {b f g h : ℝ}
open ArithmeticFunction

lemma odd_norm (hp : p.Prime) (h : 2 < p) :
    normCost p = 1 + 4/((p:ℝ)-2) := by
  have hh := normCost_eq (p^1)
  rw [Nat.sum_divisors_prime_pow hp,sum_range_succ,sum_range_one,pow_zero,
    unitCost_one,cellWeight_mul.map_one,unitCost_on_power hp 0,pow_one,cellWeight_odd hp h] at hh
  norm_num at hh
  exact hh

lemma norm_eight : normCost (2^3) = 8 := by
  rw [normCost_eq,Nat.sum_divisors_prime_pow Nat.prime_two,
    sum_range_succ,sum_range_succ,sum_range_succ,sum_range_one,pow_zero,unitCost_one,
    cellWeight_mul.map_one,unitCost_on_power Nat.prime_two 0,cellWeight_two 0,
    unitCost_on_power Nat.prime_two 1,cellWeight_two 1,unitCost_on_power Nat.prime_two 2,
    cellWeight_two 2]
  norm_num

lemma levelPhi_bagua : levelPhi 9240 = 3840 := by
  rw [levelPhi_eq,show 2*9240=18480 by rfl,bagua_phi];norm_num

theorem normCost_bagua : levelPhi 9240 * normCost 9240 = 931840 := by
  rw [levelPhi_bagua,show (9240:ℕ) = 2^3*3*5*7*11 by rfl,
    normCost_mul.map_mul_of_coprime (by decide : Nat.Coprime (2^3*3*5*7) 11),
    normCost_mul.map_mul_of_coprime (by decide : Nat.Coprime (2^3*3*5) 7),
    normCost_mul.map_mul_of_coprime (by decide : Nat.Coprime (2^3*3) 5),
    normCost_mul.map_mul_of_coprime (by decide : Nat.Coprime (2^3) 3),
    norm_eight,
    odd_norm (by decide : Nat.Prime 3) (by decide),
    odd_norm (by decide : Nat.Prime 5) (by decide),
    odd_norm (by decide : Nat.Prime 7) (by decide),
    odd_norm (by decide : Nat.Prime 11) (by decide)]
  norm_num

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormInversionV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 760000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {l : Fin m → ℕ} {w : Fin m → ℝ}
variable {N : ℕ} {a : Fin m → ZMod M} {u : ℕ → ℝ} {J : Finset ℕ} {b f g h : ℝ}
open ArithmeticFunction

def undo (b : ℕ → ℝ) (n : ℕ) :=
  ∑ x ∈ n.divisorsAntidiagonal, (moebius x.1:ℝ) * b x.2

def unsignedUndo (b : ℕ → ℝ) (n : ℕ) :=
  ∑ x ∈ n.divisorsAntidiagonal, |(moebius x.1:ℝ)| * b x.2

lemma undo_upper (g : ℕ → ℝ) (hn : 0 < n) :
    |g n| ≤ unsignedUndo (fun d => |divisorRow g d|) n := by
  rw [←divisor_inverse g hn]
  exact (abs_sum_le_sum_abs _ _).trans (le_of_eq
    (sum_congr rfl fun _ _ => abs_mul _ _))

lemma undo_right (b : ℕ → ℝ) (hn : 0 < n) :
    divisorRow (undo b) n = b n :=
  (sum_eq_iff_sum_mul_moebius_eq (f:=undo b) (g:=b)).mpr (fun _ _ => rfl) n hn

lemma undo_hit (b : ℕ → ℝ) (hb : ∀ d, 0 ≤ b d) (hn : 0 < n) :
    |undo (fun d => (liouville d:ℝ)*b d) n| = unsignedUndo b n := by
  have he : undo (fun d => (liouville d:ℝ)*b d) n =
      (liouville n:ℝ) * unsignedUndo b n := by
    rw [undo,unsignedUndo,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [←mul_assoc,←Int.cast_mul,signed_factor,(Nat.mem_divisorsAntidiagonal.mp hi).1,
      Int.cast_mul,Int.cast_abs]
    ring
  rw [he,abs_mul,abs_liouville_real hn,one_mul]
  exact abs_of_nonneg (sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hb i.2))

theorem sum_unsigned (M : ℕ) (b : ℕ → ℝ) :
    ∑ d ∈ M.divisors, unsignedUndo b d =
      ∑ r ∈ M.divisors, (unitCost r:ℝ) * b (M/r) := by
  let u : ArithmeticFunction ℝ := ⟨fun n => |(moebius n:ℝ)|,by simp⟩
  let a : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else b n,by simp⟩
  have h₁ : u * zeta = (unitCost:ArithmeticFunction ℝ) := by
    ext n
    simp only [coe_mul_zeta_apply,intCoe_apply,unitCost_eq,Int.cast_sum,Int.cast_abs]
    rfl
  have h₂ (d : ℕ) : unsignedUndo b d = (u*a) d := by
    rw [unsignedUndo,ArithmeticFunction.mul_apply]
    refine sum_congr rfl fun i hi => ?_
    have hp : 0 < i.2 := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hi)
    simp [u,a,hp.ne']
  simp only [h₂]
  rw [←coe_mul_zeta_apply,mul_right_comm,h₁,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun i j => ((unitCost:ArithmeticFunction ℝ) i) * a j]
  refine sum_congr rfl fun i hi => ?_
  have hp := Nat.mem_divisors.mp hi
  have ht : M / i ≠ 0 :=
    (Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hp.1,hp.2⟩)).ne'
  simp [a,ht]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormCostV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 760000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {l : Fin m → ℕ} {w : Fin m → ℝ}
variable {N : ℕ} {a : Fin m → ZMod M} {u : ℕ → ℝ} {J : Finset ℕ} {b f g h : ℝ}
open ArithmeticFunction

def weightedEnergy (M : ℕ) (b : ℕ → ℝ) :=
  ∑ r ∈ M.divisors, cellWeight r * b (M/r)^2

lemma complement_pos (hr : r ∈ M.divisors) : 0 < M/r := by
  have h := Nat.mem_divisors.mp hr
  exact Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd h.1,h.2⟩)

lemma weighted_CS (M : ℕ) (b : ℕ → ℝ) :
    (∑ r ∈ M.divisors, (unitCost r:ℝ) * |b (M/r)|)^2 ≤ normCost M * weightedEnergy M b := by
  let g (r : ℕ) := Real.sqrt (cellWeight r)
  have hg (r : ℕ) (hr : r ∈ M.divisors) : 0 < g r :=
    Real.sqrt_pos.mpr (cellWeight_pos (Nat.pos_of_mem_divisors hr))
  have hsq (r : ℕ) (hr : r ∈ M.divisors) : g r ^ 2 = cellWeight r :=
    Real.sq_sqrt (cellWeight_pos (Nat.pos_of_mem_divisors hr)).le
  let a (r : ℕ) := (unitCost r:ℝ)/g r
  let f (r : ℕ) := g r * |b (M/r)|
  have h₀ : (∑ r ∈ M.divisors, a r*f r) =
      ∑ r ∈ M.divisors, (unitCost r:ℝ) * |b (M/r)| := by
    exact sum_congr rfl fun i hi => by dsimp [a,f];rw [←mul_assoc,div_mul_cancel₀ _ (hg i hi).ne']
  have h₁ : ∑ r ∈ M.divisors, a r^2 = normCost M := by
    rw [normCost_eq]
    exact sum_congr rfl fun i hi => by dsimp [a];rw [div_pow,hsq i hi]
  have h₂ : ∑ r ∈ M.divisors, f r^2 = weightedEnergy M b := by
    exact sum_congr rfl fun i hi => by dsimp [f];rw [mul_pow,hsq i hi,sq_abs]
  rw [←h₀,←h₁,←h₂]
  exact sum_mul_sq_le_sq_mul_sq _ a f

theorem weighted_inverse (M : ℕ) (g : ℕ → ℝ) :
    (∑ d ∈ M.divisors, |g d|)^2 ≤ normCost M * weightedEnergy M (divisorRow g) := by
  apply le_trans _ (weighted_CS M (divisorRow g))
  rw [←sum_unsigned M (fun d => |divisorRow g d|)]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _)
    (sum_le_sum fun d hd => undo_upper g (Nat.pos_of_mem_divisors hd)) _

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormSaturateV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 760000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {l : Fin m → ℕ} {w : Fin m → ℝ}
variable {N : ℕ} {a : Fin m → ZMod M} {u : ℕ → ℝ} {J : Finset ℕ} {b f g h : ℝ}
open ArithmeticFunction

def maxProfile (M d : ℕ) := (unitCost (M/d):ℝ) / cellWeight (M/d)

def maxInput (M : ℕ) := undo (fun d => (liouville d:ℝ)*maxProfile M d)

lemma maxProfile_nonneg (M d : ℕ) : 0 ≤ maxProfile M d := by
  have hc : 0 ≤ cellWeight (M/d) := by
    rcases (M/d).eq_zero_or_pos with h|h
    · simp [h]
    · exact (cellWeight_pos h).le
  have ht : 0 ≤ unitCost (M/d) := by rw [unitCost_eq]; exact sum_nonneg fun _ _ => abs_nonneg _
  exact div_nonneg (by exact_mod_cast ht) hc

lemma profile_flip (hr : r ∈ M.divisors) :
    maxProfile M (M/r) = (unitCost r:ℝ) / cellWeight r := by
  have h := Nat.mem_divisors.mp hr
  rw [maxProfile,Nat.div_div_self h.1 h.2]

theorem max_norm (M : ℕ) :
    ∑ d ∈ M.divisors, |maxInput M d| = normCost M := by
  calc
    _ = ∑ d ∈ M.divisors, unsignedUndo (maxProfile M) d :=
      sum_congr rfl fun d hd => undo_hit _ (maxProfile_nonneg M) (Nat.pos_of_mem_divisors hd)
    _ = _ := by
      rw [sum_unsigned,normCost_eq]
      exact sum_congr rfl fun r hr => by rw [profile_flip hr,←mul_div_assoc,←sq]

theorem max_energy (M : ℕ) :
    weightedEnergy M (divisorRow (maxInput M)) = normCost M := by
  rw [weightedEnergy,normCost_eq]
  refine sum_congr rfl fun r hr => ?_
  have hh : (liouville (M/r):ℝ)^2 = 1 := by rw [←sq_abs,abs_liouville_real (complement_pos hr),one_pow]
  rw [maxInput,undo_right _ (complement_pos hr),mul_pow,hh,one_mul,profile_flip hr,div_pow]
  have h0 := (cellWeight_pos (Nat.pos_of_mem_divisors hr)).ne'
  field_simp

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormCompatibleV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 760000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {l : Fin m → ℕ} {w : Fin m → ℝ}
variable {N : ℕ} {a : Fin m → ZMod M} {u : ℕ → ℝ} {J : Finset ℕ} {b f g h : ℝ}
open ArithmeticFunction

def GoodBase (M : ℕ) := ∀ a b : ℕ, a*b = M → levelPhi M = levelPhi a * levelPhi b

theorem good_two (k : ℕ) : GoodBase (2^k) := by
  intro a b h
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show a ∣ 2^k from ⟨b,h.symm⟩)
  have hh : b = 2^(k-j) := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^j)
    rw [h,←pow_add,Nat.add_sub_of_le hj]
  rw [hh,levelPhi_two,levelPhi_two,levelPhi_two,←pow_add,Nat.add_sub_of_le hj]

theorem GoodBase.attach (hM : GoodBase M) (hp : p.Prime) (h : Nat.Coprime M p) :
    GoodBase (M*p) := by
  have hh (a b : ℕ) (ha : p ∣ a) (hab : a*b = M*p) :
      levelPhi (M*p) = levelPhi a * levelPhi b := by
    obtain ⟨u,rfl⟩ := ha
    rw [mul_assoc,mul_comm M p] at hab
    have hu := Nat.eq_of_mul_eq_mul_left hp.pos hab
    have hc := h.coprime_dvd_left (show u ∣ M from ⟨b,hu.symm⟩)
    rw [levelPhi_mul.map_mul_of_coprime h,hM u b hu,
      levelPhi_mul.map_mul_of_coprime hc.symm]
    ring
  intro a b he
  have hd : p ∣ a*b := he.symm ▸ dvd_mul_left p M
  rcases hp.dvd_mul.mp hd with ha|hb
  · exact hh _ _ ha he
  · rw [mul_comm (levelPhi a)];exact hh _ _ hb ((mul_comm b a).trans he)

theorem good_bagua : GoodBase 9240 :=
  ((((good_two 3).attach (p:=3) (by decide) (by decide)).attach (p:=5) (by decide)
    (by decide)).attach (p:=7) (by decide) (by decide)).attach (p:=11) (by decide) (by decide)

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormJointV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 760000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {l : Fin m → ℕ} {w : Fin m → ℝ}
variable {N : ℕ} {a : Fin m → ZMod M} {u : ℕ → ℝ} {J : Finset ℕ} {b f g h : ℝ}
open ArithmeticFunction

lemma crossing (hr : r ∣ M) (hn : n ∣ M) : n ∣ M/r ↔ r ∣ M/n := by
  rw [Nat.dvd_div_iff_mul_dvd hr,Nat.dvd_div_iff_mul_dvd hn,mul_comm]

theorem cell_overlap (hM : GoodBase M) (hp : M ≠ 0) (h : n ∣ M) :
    ∑ r ∈ M.divisors, (if n ∣ M/r then cellWeight r else 0) = levelPhi M*(1/levelPhi n) := by
  have h' : 0 < levelPhi n := by
    rw [levelPhi_eq]
    exact Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos (by decide) (Nat.pos_of_dvd_of_pos h (by omega))))
  calc
    _ = ∑ r ∈ M.divisors, (if r ∣ M/n then cellWeight r else 0) := by
      exact sum_congr rfl fun r hr => by simp only [crossing (Nat.mem_divisors.mp hr).1 h]
    _ = _ := by
      rw [←sum_filter,Nat.divisors_filter_dvd_of_dvd hp (Nat.div_dvd_of_dvd h),cellWeight_total,
        hM n (M/n) (Nat.mul_div_cancel' h)]
      field_simp

variable {f : Fin m → ℕ}

lemma FullLevels.cross (h : FullLevels M l f) (hM : GoodBase M) (i j : Fin m) :
    ∑ r ∈ M.divisors, (if f i ∣ M/r ∧ f j ∣ M/r then cellWeight r else 0) =
      levelPhi M * levelGram l i j := by
  have hi := Nat.mem_divisors.mp (h.member i)
  have hj := Nat.mem_divisors.mp (h.member j)
  rw [levelGram,h.label,h.label,Nat.lcm_mul_left]
  simpa only [Nat.lcm_dvd_iff,levelPhi_eq] using
    cell_overlap hM hi.2 (Nat.lcm_dvd hi.1 hj.1)

lemma FullLevels.sieve (h : FullLevels M l f) (g : ℕ → ℝ) (hr : r ∈ M.divisors) :
    divisorRow g (M/r) = ∑ i, if f i ∣ M/r then g (f i) else 0 := by
  have hh := Nat.mem_divisors.mp hr
  rw [divisorRow,←Nat.divisors_filter_dvd_of_dvd hh.2 (Nat.div_dvd_of_dvd hh.1),sum_filter,
    ←h.onto,sum_image h.inj.injOn]

end AegisOmega.KernelMean.Packet.Dyadic
end
end

/- AegisSieveFormGramV1 -/
section
open Finset Filter
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open GqAnalytic Twist TwistBox
open AegisOmega.ClassSupply
open scoped Classical Topology
set_option maxHeartbeats 760000
variable {X Y k p M n q r U Q d m : ℕ} {P S : Finset ℕ}
variable {ε δ σ γ β A B C D K L R H T V W Z t v s c : ℝ}
variable {l : Fin m → ℕ} {w : Fin m → ℝ}
variable {N : ℕ} {a : Fin m → ZMod M} {u : ℕ → ℝ} {J : Finset ℕ} {b f g h : ℝ}
open ArithmeticFunction
variable {f : Fin m → ℕ}

theorem FullLevels.gram (h : FullLevels M l f) (hM : GoodBase M) (g : ℕ → ℝ) :
    weightedEnergy M (divisorRow g) = levelPhi M * rowForm (levelGram l) (g ∘ f) := by
  calc
    _ = ∑ r ∈ M.divisors, ∑ i, ∑ j, g (f i) * g (f j) *
        (if f i ∣ M/r ∧ f j ∣ M/r then cellWeight r else 0) := by
      refine sum_congr rfl fun r hr => ?_
      rw [h.sieve g hr,sq,sum_mul_sum]
      simp only [mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases hi : f i ∣ M/r <;> by_cases hj : f j ∣ M/r <;> simp [hi,hj,mul_comm]
    _ = _ := by
      rw [rowForm,sum_comm]
      simp only [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [←mul_sum,h.cross hM]
      simp only [Function.comp_apply]
      ring

theorem FullLevels.gram_bound (h : FullLevels M l f) (hM : GoodBase M) (hm : 0 < m)
    (w : Fin m → ℝ) : (rowSize w)^2 ≤
      (levelPhi M * normCost M) * rowForm (levelGram l) w := by
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨v,hv⟩ := h.inj.hasLeftInverse
  let g := w ∘ v
  have he : g ∘ f = w := funext fun i => congrArg w (hv i)
  rw [←he,h.norm, mul_comm (levelPhi M),mul_assoc,←h.gram hM]
  exact weighted_inverse M g

theorem FullLevels.gram_hit (h : FullLevels M l f) (hM : GoodBase M) :
    ∃ w, rowSize w = normCost M ∧
      levelPhi M * rowForm (levelGram l) w = normCost M := by
  exact ⟨maxInput M ∘ f, (h.norm _).trans (max_norm M),
    (h.gram hM _).symm.trans (max_energy M)⟩

theorem bagua_gram_optimal (A : ℝ) :
    (∀ w : Fin 64 → ℝ, (rowSize w)^2 ≤ A * rowForm (levelGram baguaLevel) w) ↔
    931840 ≤ A := by
  have hr := normCost_bagua
  rw [levelPhi_bagua] at hr
  have h (w : Fin 64 → ℝ) := bagua_table.gram_bound good_bagua (by decide) w
  simp only [normCost_bagua] at h
  constructor
  · intro hh
    obtain ⟨w,hw,hg⟩ := bagua_table.gram_hit good_bagua
    specialize hh w
    rw [hw] at hh
    rw [levelPhi_bagua] at hg
    have hn : normCost 9240 = 728/3 := by linarith only [hr]
    rw [hn] at hh hg
    rw [show rowForm (levelGram baguaLevel) w = 91/1440 by linarith only [hg]] at hh
    linarith only [hh]
  · intro hx w
    have hp : 0 ≤ rowForm (levelGram baguaLevel) w := by
      linarith only [h w,sq_nonneg (rowSize w)]
    exact (h w).trans (mul_le_mul_of_nonneg_right hx hp)

end AegisOmega.KernelMean.Packet.Dyadic
end
end
