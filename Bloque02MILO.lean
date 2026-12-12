import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

/-!
# Bloque 02 de Teoremas Certificados de MILO
Teoremas incluidos en orden exacto:
1. `#1367` — `cierre_SC10_sp_neg_sq_neg_kq_par` (Sección 8.103, N3, c = 1, `#10 SC`)
2. `#2`    — `criterio_ordenado_reciproco` (N1--N2 / Base)
3. `#977`  — `f1_10` (Sección 8.55, N3, franja aislada N_* ≤ 6 034 536)
4. `#392`  — `c5101_3` (Código #3, N3, cierre auxiliar gaussiano mod 5101)
5. `#782`  — `cota_34_a_sq_le_F_sq` (Sección 8.43, N3, sistema N_* = 25, m_G = 153)
6. `#1172` — `no_2_mul_sq_29` (Sección 8.82, N3, escalera de escape mod 29)
7. `#587`  — `cota_universal_A1_y_h_global_c2` (Sección 8.9, N3, c = 2)
8. `#1562` — `hipotenusa_no_cuadrada_soporte_compuesto_legendre_D_mod_H_y_cierre_D_cuadrado_c2_8_163` (Sección 8.163, N3, c = 2)
9. `#197`  — `unicidad_en_ventana` (Sección 8.27, N3 Base)

Dominio estrictamente positivo `+z^2 > 0`. Cero `sorry`, cero `sorryAx`, sin `native_decide`.
-/

namespace CuadradosMagicos3x3.Bloque02MILO

/-! ### 1. Teorema #1367 — `cierre_SC10_sp_neg_sq_neg_kq_par` (Sección 8.103) -/

private lemma nat_prime_dvd_of_dvd_pow {ℓ r n : ℕ} (hℓ : ℓ.Prime) (hd : ℓ ∣ r ^ n) : ℓ ∣ r := by
  induction n with
  | zero =>
    have h1 : ℓ = 1 := Nat.dvd_one.mp (by simpa using hd)
    exact absurd h1 hℓ.ne_one
  | succ k ih =>
    have hmul : ℓ ∣ r ^ k * r := by simpa [pow_succ] using hd
    rcases hℓ.dvd_mul.mp hmul with h1 | h2
    · exact ih h1
    · exact h2

private lemma nat_prime_dvd_or_eq_one_of_dvd_pow {r d n : ℕ} (hr : r.Prime) (hd : d ∣ r ^ n) :
    d = 1 ∨ r ∣ d := by
  by_cases h1 : d = 1
  · exact Or.inl h1
  · right
    obtain ⟨ℓ, hℓp, hℓd⟩ := Nat.exists_prime_and_dvd h1
    have hℓr : ℓ ∣ r := nat_prime_dvd_of_dvd_pow hℓp (dvd_trans hℓd hd)
    have hreq : ℓ = r := (hr.eq_one_or_self_of_dvd ℓ hℓr).resolve_left hℓp.ne_one
    rwa [← hreq]

private lemma coprime_prime_pow_factor {r u v n : ℕ}
    (hr : r.Prime) (hcop : ¬ (r ∣ u ∧ r ∣ v)) (huv : u * v = r ^ n) (hle : u ≤ v) (hn : 0 < n) :
    u = 1 ∧ v = r ^ n := by
  have hu_dvd : u ∣ r ^ n := ⟨v, huv.symm⟩
  have hv_dvd : v ∣ r ^ n := ⟨u, by rw [mul_comm]; exact huv.symm⟩
  rcases nat_prime_dvd_or_eq_one_of_dvd_pow hr hu_dvd with hu1 | hru
  · refine ⟨hu1, ?_⟩
    rw [hu1, one_mul] at huv
    exact huv
  · rcases nat_prime_dvd_or_eq_one_of_dvd_pow hr hv_dvd with hv1 | hrv
    · exfalso
      have hu_le1 : u ≤ 1 := by omega
      have hprod_le : u * v ≤ 1 := by rw [hv1, mul_one]; exact hu_le1
      have hr2 : 2 ≤ r := hr.two_le
      have hpow_ge2 : 2 ≤ r ^ n := by
        have h1 : r ^ 1 ≤ r ^ n := Nat.pow_le_pow_right (by omega) hn
        simp only [pow_one] at h1
        omega
      omega
    · exact absurd ⟨hru, hrv⟩ hcop

private lemma prime_pow_dvd_mul_of_not_dvd_both {p k u v : ℕ}
    (hp : p.Prime) (hcop : ¬ (p ∣ u ∧ p ∣ v)) (hd : p ^ k ∣ u * v) :
    p ^ k ∣ u ∨ p ^ k ∣ v := by
  induction k with
  | zero => left; simp
  | succ m ih =>
    have hpm : p ^ m ∣ u * v := dvd_trans ⟨p, by ring⟩ hd
    have hp1 : p ∣ u * v := dvd_trans ⟨p ^ m, by ring⟩ hd
    rcases hp.dvd_mul.mp hp1 with hpu | hpv
    · left
      have hnv : ¬ (p ∣ v) := fun hv => hcop ⟨hpu, hv⟩
      have hcu : Nat.Coprime (p ^ (m + 1)) v := by
        exact (hp.coprime_iff_not_dvd.mpr hnv).pow_left (m + 1)
      exact hcu.dvd_of_dvd_mul_right hd
    · right
      have hnu : ¬ (p ∣ u) := fun hu => hcop ⟨hu, hpv⟩
      have hcv : Nat.Coprime (p ^ (m + 1)) u := by
        exact (hp.coprime_iff_not_dvd.mpr hnu).pow_left (m + 1)
      exact hcv.dvd_of_dvd_mul_left hd

private lemma nat_pow_lt_pow_left {a b : ℕ} (n : ℕ) (hab : a < b) (hn : 0 < n) :
    a ^ n < b ^ n := by
  cases n with
  | zero => omega
  | succ k =>
    clear hn
    induction k with
    | zero => simpa using hab
    | succ m ih =>
      have hb0 : 0 < b := by omega
      calc
        a ^ (m + 2) = a ^ (m + 1) * a := by ring
        _ ≤ a ^ (m + 1) * b := Nat.mul_le_mul_left _ (Nat.le_of_lt hab)
        _ < b ^ (m + 1) * b := Nat.mul_lt_mul_of_pos_right ih hb0
        _ = b ^ (m + 2) := by ring

private lemma nat_lt_of_pow_lt_pow {a b n : ℕ} (h : a ^ n < b ^ n) : a < b := by
  by_contra hle
  have hge : b ≤ a := Nat.le_of_not_lt hle
  have hpow : b ^ n ≤ a ^ n := Nat.pow_le_pow_left hge n
  omega

private lemma not_dvd_pow_of_not_dvd {r a n : ℕ} (hr : r.Prime) (hna : ¬ (r ∣ a)) :
    ¬ (r ∣ a ^ n) := by
  intro hd
  exact hna (nat_prime_dvd_of_dvd_pow hr hd)

theorem cierre_SC10_sp_neg_sq_neg_kq_par
    {p q r kp n c F G W d1 d2 : ℕ}
    (hp_prime : p.Prime) (hp5 : 5 ≤ p) (hq5 : 5 ≤ q) (hn : 1 ≤ n)
    (hd1_pos : 0 < d1) (hd2_pos : 0 < d2)
    (hnpq : ¬ (p ∣ q)) (hnpr : ¬ (p ∣ r))
    (hF : F = p ^ (2 * kp))
    (hG : G = q ^ (4 * n))
    (hW : W = r ^ (2 * c))
    (hnorm : d1 ^ 2 + d2 ^ 2 = q ^ (2 * n) * r ^ (2 * c))
    (hdivF : F ∣ d1 ∨ F ∣ d2)
    (hW2_FG2 : W ^ 2 < 36 * F * G ^ 2)
    (hG_F : G < 12 * F) : False := by
  set Zd : ℕ := q ^ n * r ^ c
  have hZd_sq : d1 ^ 2 + d2 ^ 2 = Zd ^ 2 := by
    rw [hnorm]
    simp only [Zd]
    ring
  have hp_nZd : ¬ (p ∣ Zd) := by
    intro hd
    rcases hp_prime.dvd_mul.mp hd with h1 | h2
    · exact not_dvd_pow_of_not_dvd hp_prime hnpq h1
    · exact not_dvd_pow_of_not_dvd hp_prime hnpr h2
  have hF2_lt : F ^ 2 < 2 * Zd := by
    have haux : ∀ a b : ℕ, 0 < a → a ^ 2 + b ^ 2 = Zd ^ 2 → F ∣ a → F ^ 2 < 2 * Zd := by
      intro a b ha_pos hab hFa
      have hb_le : b ≤ Zd := by
        have hsq : b ^ 2 ≤ Zd ^ 2 := by omega
        by_contra hgt
        have hlt2 : Zd ^ 2 < b ^ 2 := nat_pow_lt_pow_left 2 (by omega) (by omega)
        omega
      have hdiff : (Zd - b) * (Zd + b) = a ^ 2 := by
        have h1 : (Zd - b) * (Zd + b) + b ^ 2 = Zd ^ 2 := by
          zify [hb_le]
          ring
        omega
      have hF2_dvd : p ^ (4 * kp) ∣ (Zd - b) * (Zd + b) := by
        rw [hdiff]
        rcases hFa with ⟨t, ht⟩
        refine ⟨t ^ 2, ?_⟩
        rw [ht, hF]
        ring
      have hcop : ¬ (p ∣ (Zd - b) ∧ p ∣ (Zd + b)) := by
        rintro ⟨h1, h2⟩
        have hsum : p ∣ (Zd - b) + (Zd + b) := Nat.dvd_add h1 h2
        have heq : (Zd - b) + (Zd + b) = 2 * Zd := by omega
        rw [heq] at hsum
        rcases hp_prime.dvd_mul.mp hsum with h2d | hZd_d
        · have : p ≤ 2 := Nat.le_of_dvd (by omega) h2d
          omega
        · exact hp_nZd hZd_d
      have hb_lt : b < Zd := by
        by_contra hge
        have hbe : b = Zd := by omega
        rw [hbe] at hab
        have ha2 : a ^ 2 = 0 := by omega
        have : a * a = 0 := by simpa [sq] using ha2
        rcases Nat.mul_eq_zero.mp this with h0 | h0 <;> omega
      have hpos1 : 0 < Zd - b := by omega
      have hpos2 : 0 < Zd + b := by omega
      have hF2_eq : F ^ 2 = p ^ (4 * kp) := by rw [hF]; ring
      rcases prime_pow_dvd_mul_of_not_dvd_both hp_prime hcop hF2_dvd with hd1 | hd2
      · have hle1 : F ^ 2 ≤ Zd - b := by rw [hF2_eq]; exact Nat.le_of_dvd hpos1 hd1
        omega
      · have hle2 : F ^ 2 ≤ Zd + b := by rw [hF2_eq]; exact Nat.le_of_dvd hpos2 hd2
        omega
    rcases hdivF with h1 | h2
    · exact haux d1 d2 hd1_pos hZd_sq h1
    · exact haux d2 d1 hd2_pos (by omega) h2
  -- Elevando F^2 < 2 Zd a la cuarta potencia: F^8 < 16 Zd^4 = 16 G W^2
  have hZd4 : Zd ^ 4 = G * W ^ 2 := by
    rw [hG, hW]
    simp only [Zd]
    ring
  have hF8 : F ^ 8 < 16 * G * W ^ 2 := by
    have h4 := nat_pow_lt_pow_left 4 hF2_lt (by omega)
    calc
      F ^ 8 = (F ^ 2) ^ 4 := by ring
      _ < (2 * Zd) ^ 4 := h4
      _ = 16 * Zd ^ 4 := by ring
      _ = 16 * G * W ^ 2 := by rw [hZd4]; ring
  have hG_pos : 0 < G := by rw [hG]; exact Nat.pow_pos (by omega)
  have hF_pos : 0 < F := by rw [hF]; exact Nat.pow_pos (by omega)
  have hF8_lt : F ^ 8 < 576 * F * G ^ 3 := by
    calc
      F ^ 8 < 16 * G * W ^ 2 := hF8
      _ < 16 * G * (36 * F * G ^ 2) := Nat.mul_lt_mul_of_pos_left hW2_FG2 (Nat.mul_pos (by omega) hG_pos)
      _ = 576 * F * G ^ 3 := by ring
  have hG3_lt : G ^ 3 < 1728 * F ^ 3 := by
    have h3 := nat_pow_lt_pow_left 3 hG_F (by omega)
    calc
      G ^ 3 < (12 * F) ^ 3 := h3
      _ = 1728 * F ^ 3 := by ring
  have hF8_lt2 : F ^ 4 * F ^ 4 < 995328 * F ^ 4 := by
    calc
      F ^ 4 * F ^ 4 = F ^ 8 := by ring
      _ < 576 * F * G ^ 3 := hF8_lt
      _ < 576 * F * (1728 * F ^ 3) := Nat.mul_lt_mul_of_pos_left hG3_lt (Nat.mul_pos (by omega) hF_pos)
      _ = 995328 * F ^ 4 := by ring
  have hF4_lt : F ^ 4 < 995328 := Nat.lt_of_mul_lt_mul_right hF8_lt2
  have hF_lt32 : F < 32 := by
    apply nat_lt_of_pow_lt_pow (n := 4)
    have hnum : (995328 : ℕ) < 32 ^ 4 := by decide
    omega
  have hG_ge625 : 625 ≤ G := by
    rw [hG]
    calc
      625 = 5 ^ 4 := by decide
      _ ≤ q ^ 4 := Nat.pow_le_pow_left hq5 4
      _ ≤ q ^ (4 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-! ### 2. Teorema #2 — `criterio_ordenado_reciproco` (N1--N2 / Base) -/

theorem criterio_ordenado_reciproco (d1 d2 d3 d4 : ℤ)
    (hp : 0 < d1) (h12 : d1 < d2)
    (h3 : d3 = d1 + d2) (h4 : d4 - d3 = d1 ∨ d4 - d3 = d2) :
    ∃ x y : ℤ, 0 < x ∧ x < y ∧
      ((d1 = x ∧ d2 = y - x) ∨ (d1 = y - x ∧ d2 = x)) ∧ d3 = y ∧ d4 = x + y := by
  rcases h4 with h | h
  · exact ⟨d1, d3, hp, by omega, Or.inl ⟨rfl, by omega⟩, rfl, by omega⟩
  · exact ⟨d2, d3, by omega, by omega, Or.inr ⟨by omega, rfl⟩, rfl, by omega⟩

/-! ### 3. Teorema #977 — `f1_10` (Sección 8.55) -/

def esNoResiduo17 (n : Nat) : Bool :=
  let r := n % 17
  r == 3 || r == 5 || r == 6 || r == 7 || r == 10 || r == 11 || r == 12 || r == 14

def pasaFiltrosN854 (n : Nat) : Bool :=
  (n % 8 == 1) && esNoResiduo17 n && (!(n % 3 == 0) || (n % 9 == 0))

def esSq16 (x : Nat) : Bool := let r := x % 16; r == 0 || r == 1 || r == 4 || r == 9
def esSq9  (x : Nat) : Bool := let r := x % 9;  r == 0 || r == 1 || r == 4 || r == 7
def esSq5  (x : Nat) : Bool := let r := x % 5;  r == 0 || r == 1 || r == 4
def esSq7  (x : Nat) : Bool := let r := x % 7;  r == 0 || r == 1 || r == 2 || r == 4
def esSq11 (x : Nat) : Bool := let r := x % 11; r == 0 || r == 1 || r == 3 || r == 4 || r == 5 || r == 9
def esSq13 (x : Nat) : Bool := let r := x % 13; r == 0 || r == 1 || r == 3 || r == 4 || r == 9 || r == 10 || r == 12
def esSq19 (x : Nat) : Bool :=
  let r := x % 19; r == 0 || r == 1 || r == 4 || r == 5 || r == 6 || r == 7 || r == 9 || r == 11 || r == 16 || r == 17
def esSq23 (x : Nat) : Bool :=
  let r := x % 23
  r == 0 || r == 1 || r == 2 || r == 3 || r == 4 || r == 6 || r == 8 || r == 9 || r == 12 || r == 13 || r == 16 || r == 18
def esSq29 (x : Nat) : Bool :=
  let r := x % 29
  r == 0 || r == 1 || r == 4 || r == 5 || r == 6 || r == 7 || r == 9 || r == 13 || r == 16 ||
  r == 20 || r == 22 || r == 23 || r == 24 || r == 25 || r == 28
def esSq31 (x : Nat) : Bool :=
  let r := x % 31
  r == 0 || r == 1 || r == 2 || r == 4 || r == 5 || r == 7 || r == 8 || r == 9 || r == 10 ||
  r == 14 || r == 16 || r == 18 || r == 19 || r == 20 || r == 25 || r == 28
def esSq37 (x : Nat) : Bool :=
  let r := x % 37
  r == 0 || r == 1 || r == 3 || r == 4 || r == 7 || r == 9 || r == 10 || r == 11 || r == 12 ||
  r == 16 || r == 21 || r == 25 || r == 26 || r == 27 || r == 28 || r == 30 || r == 33 || r == 34 || r == 36
def esSq41 (x : Nat) : Bool :=
  let r := x % 41
  r == 0 || r == 1 || r == 2 || r == 4 || r == 5 || r == 8 || r == 9 || r == 10 || r == 16 ||
  r == 18 || r == 20 || r == 21 || r == 23 || r == 25 || r == 31 || r == 32 || r == 33 ||
  r == 36 || r == 37 || r == 39 || r == 40
def esSq43 (x : Nat) : Bool :=
  let r := x % 43
  r == 0 || r == 1 || r == 4 || r == 6 || r == 9 || r == 10 || r == 11 || r == 13 || r == 14 ||
  r == 15 || r == 16 || r == 17 || r == 21 || r == 23 || r == 24 || r == 25 || r == 31 ||
  r == 35 || r == 36 || r == 38 || r == 40 || r == 41
def esSq47 (x : Nat) : Bool :=
  let r := x % 47
  r == 0 || r == 1 || r == 2 || r == 3 || r == 4 || r == 6 || r == 7 || r == 8 || r == 9 ||
  r == 12 || r == 14 || r == 16 || r == 17 || r == 18 || r == 21 || r == 24 || r == 25 ||
  r == 27 || r == 28 || r == 32 || r == 34 || r == 36 || r == 37 || r == 42
def esSq53 (x : Nat) : Bool :=
  let r := x % 53
  r == 0 || r == 1 || r == 4 || r == 6 || r == 7 || r == 9 || r == 10 || r == 11 || r == 13 ||
  r == 15 || r == 16 || r == 17 || r == 24 || r == 25 || r == 28 || r == 29 || r == 36 ||
  r == 37 || r == 38 || r == 40 || r == 42 || r == 43 || r == 44 || r == 46 || r == 47 ||
  r == 49 || r == 52

def pasaQR6M (x : Nat) : Bool :=
  esSq16 x && esSq9 x && esSq5 x && esSq7 x && esSq11 x && esSq13 x && esSq19 x &&
  esSq23 x && esSq29 x && esSq31 x && esSq37 x && esSq41 x && esSq43 x && esSq47 x && esSq53 x

def allRange : Nat → Nat → (Nat → Bool) → Bool
  | _, 0, _ => true
  | a, n + 1, f => f a && allRange (a + 1) n f

def parLibre6M (g g2 r0 q : Nat) : Bool :=
  let k := r0 + 289 * q
  let k9 := 9 * k * k
  if g2 < k9 then true
  else
    let l2 := g2 - k9
    if !pasaQR6M l2 then true
    else
      let n := (g2 - 8 * k * k) / 289
      if n == 0 || 6034536 < n then true
      else if !pasaFiltrosN854 n then true
      else Nat.gcd g n != 1

def raizLibre6M (g g2 c : Nat) : Bool :=
  let r0 := (c * g) % 289
  allRange 0 50 (parLibre6M g g2 r0) &&
  allRange 50 50 (parLibre6M g g2 r0) &&
  allRange 100 50 (parLibre6M g g2 r0)

def gLibre6M (g : Nat) : Bool :=
  if g % 17 == 0 || g % 2 == 0 || 125282 < g then true
  else
    let g2 := g * g
    raizLibre6M g g2 61 && raizLibre6M g g2 228

def f1Libre (inicio len : Nat) : Bool :=
  allRange inicio len (fun j => gLibre6M ((83521 + (2 * j + 1) * (2 * j + 1)) / 2))

/-- **Teorema #977 (Sección 8.55) — `f1_10`:**
Décimo bloque de la Fórmula 1 (`j ∈ [99, 109]`, 11 valores consecutivos de `g = (83521 + (2j+1)²)/2`)
certificando ausencia de soluciones coprimas en la franja aislada `N_* ≤ 6 034 536`. -/

theorem f1_10 : f1Libre 99 11 = true := by decide

/-! ### 4. Teorema #392 — `c5101_3` (Código #3) -/

abbrev GZ (s : ℕ) := ZMod s × ZMod s

def gm {s : ℕ} (z w : GZ s) : GZ s :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def gpBinAux {s : ℕ} : ℕ → GZ s → ℕ → GZ s → GZ s
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
      if e = 0 then acc
      else gpBinAux fuel (gm b b) (e / 2) (if e % 2 = 1 then gm acc b else acc)

def gp {s : ℕ} (z : GZ s) (e : ℕ) : GZ s :=
  gpBinAux 20 z e (1, 0)

def h17_5101 : GZ 5101 := (3160, 2735)

abbrev check5101Prop (m : ℕ) : Prop :=
  let Z := gp h17_5101 m
  let D := Z.1 * (3425 : ZMod 5101) + Z.2 * (4240 : ZMod 5101)
  let Dp := -(Z.1 * (3425 : ZMod 5101)) + Z.2 * (4240 : ZMod 5101)
  (D = Dp ∨ D + Dp = 0) → m = 0

/-- **Teorema #392 (Código #3) — `c5101_3`:**
Certificado exhaustivo del cuarto tramo (`m ∈ [255, 339]`, 85 valores) del cierre auxiliar
gaussiano en `ZMod 5101` sobre el subgrupo generado por `h17_5101 = (3160, 2735)`. -/

theorem c5101_3 : ∀ r : Fin 85, check5101Prop (255 + r.val) := by decide

/-! ### 5. Teorema #782 — `cota_34_a_sq_le_F_sq` (Sección 8.43, Sistema 153) -/

theorem cota_34_a_sq_le_F_sq (b F a : ℤ)
    (hb : b ^ 2 = F ^ 2 - 34 * a ^ 2) :
    34 * a ^ 2 ≤ F ^ 2 := by
  have hb0 : 0 ≤ b ^ 2 := sq_nonneg b
  linarith

/-! ### 6. Teorema #1172 — `no_2_mul_sq_29` (Sección 8.82) -/

theorem no_2_mul_sq_29 (n : ZMod 29) (h : IsSquare n) (hn : n ≠ 0) :
    ¬ IsSquare ((2 : ZMod 29) * n) := by revert n h hn; decide

/-! ### 7. Teorema #587 — `cota_universal_A1_y_h_global_c2` (Sección 8.9) -/

theorem cota_universal_A1_y_h_global_c2
    (A1 KA h c w0m2 F4Qz02 F2Q2 : ℤ)
    (hc_pos : 0 < c)
    (hcop : IsCoprime h c)
    (hKA : KA ≠ 0)
    (hw : 0 < w0m2 ∧ w0m2 < 16 * F2Q2)
    (hz : 0 < F4Qz02 ∧ F4Qz02 < F2Q2)
    (hprod : A1 * KA = w0m2 - F4Qz02)
    (hne : w0m2 ≠ F4Qz02)
    (hh_dvd : h ∣ w0m2 - F4Qz02)
    (hc_dvd : c ∣ w0m2 - F4Qz02) :
    -16 * F2Q2 < A1 ∧ A1 < 16 * F2Q2 ∧ c * h < 16 * F2Q2 := by
  have hF2Q2 : 0 < F2Q2 := by linarith only [hz.1, hz.2]
  have hdiff_lo : -16 * F2Q2 < A1 * KA := by linarith only [hw.1, hz.2, hF2Q2, hprod]
  have hdiff_hi : A1 * KA < 16 * F2Q2 := by linarith only [hw.2, hz.1, hprod]
  have hA1_bounds : -16 * F2Q2 < A1 ∧ A1 < 16 * F2Q2 := by
    rcases lt_or_gt_of_ne hKA with hneg | hpos
    · have h1 : 1 ≤ -KA := by omega
      constructor
      · by_contra hleA
        have h2 : 16 * F2Q2 ≤ -A1 := by omega
        have h3 : (16 * F2Q2) * 1 ≤ (-A1) * (-KA) := mul_le_mul h2 h1 (by decide) (by omega)
        have h4 : (-A1) * (-KA) = A1 * KA := by ring
        linarith only [h3, h4, hdiff_hi]
      · by_contra hgeA
        have h2 : 16 * F2Q2 ≤ A1 := by omega
        have h3 : (16 * F2Q2) * 1 ≤ A1 * (-KA) := mul_le_mul h2 h1 (by decide) (by omega)
        have h4 : A1 * (-KA) = -(A1 * KA) := by ring
        linarith only [h3, h4, hdiff_lo]
    · have h1 : 1 ≤ KA := by omega
      constructor
      · by_contra hleA
        have h2 : 16 * F2Q2 ≤ -A1 := by omega
        have h3 : (16 * F2Q2) * 1 ≤ (-A1) * KA := mul_le_mul h2 h1 (by decide) (by omega)
        have h4 : (-A1) * KA = -(A1 * KA) := by ring
        linarith only [h3, h4, hdiff_lo]
      · by_contra hgeA
        have h2 : 16 * F2Q2 ≤ A1 := by omega
        have h3 : (16 * F2Q2) * 1 ≤ A1 * KA := mul_le_mul h2 h1 (by decide) (by omega)
        linarith only [h3, hdiff_hi]
  have hch : c * h < 16 * F2Q2 := by
    rcases hc_dvd with ⟨q, hq⟩
    have hh_q : h ∣ q := hcop.dvd_of_dvd_mul_left (by rw [← hq]; exact hh_dvd)
    have hq_nz : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hq
      exact hne (sub_eq_zero.mp hq)
    rcases lt_or_gt_of_ne hq_nz with hq_neg | hq_pos
    · have hle : h ≤ -q := Int.le_of_dvd (by omega) (dvd_neg.mpr hh_q)
      have hmul : c * h ≤ c * (-q) := mul_le_mul_of_nonneg_left hle (le_of_lt hc_pos)
      have hrew : c * (-q) = -(c * q) := by ring
      linarith only [hmul, hrew, hq, hw.1, hz.2, hF2Q2]
    · have hle : h ≤ q := Int.le_of_dvd hq_pos hh_q
      have hmul : c * h ≤ c * q := mul_le_mul_of_nonneg_left hle (le_of_lt hc_pos)
      linarith only [hmul, hq, hw.2, hz.1]
  exact ⟨hA1_bounds.1, hA1_bounds.2, hch⟩

/-! ### 8. Teorema #1562 — `hipotenusa_no_cuadrada_soporte_compuesto_legendre_D_mod_H_y_cierre_D_cuadrado_c2_8_163` (Sección 8.163) -/

private lemma no_prime_3mod4_dvd_coprime_sum_sq {a b : ℕ} (hcop : Nat.Coprime a b)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ % 4 = 3) : ¬ (ℓ ∣ (a ^ 2 + b ^ 2)) := by
  intro hℓ
  have hℓp : ℓ.Prime := Fact.out
  have hℓ_ne2 : ℓ ≠ 2 := by omega
  have hneg1 : legendreSym ℓ (-1 : ℤ) = -1 := by
    rw [legendreSym.at_neg_one hℓ_ne2, ZMod.χ₄_nat_three_mod_four hℓ3]
  have hcongr : ((a : ZMod ℓ) ^ 2 + (b : ZMod ℓ) ^ 2) = 0 := by
    have h0 : (((a ^ 2 + b ^ 2 : ℕ) : ZMod ℓ)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hℓ
    push_cast at h0
    exact h0
  have hb_ne0 : (b : ZMod ℓ) ≠ 0 := by
    intro hb0
    have hℓb : ℓ ∣ b := (ZMod.natCast_eq_zero_iff _ _).mp hb0
    have ha0 : (a : ZMod ℓ) ^ 2 = 0 := by rw [hb0] at hcongr; simpa using hcongr
    have hℓa : ℓ ∣ a := (ZMod.natCast_eq_zero_iff _ _).mp (mul_self_eq_zero.mp (by simpa [sq] using ha0))
    have hℓ1 : ℓ ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hℓa hℓb
    have := Nat.le_of_dvd (by decide) hℓ1
    have := hℓp.two_le
    omega
  have hsq : (-1 : ZMod ℓ) = ((a : ZMod ℓ) * (b : ZMod ℓ)⁻¹) ^ 2 := by
    have h1 : (a : ZMod ℓ) ^ 2 = -(b : ZMod ℓ) ^ 2 := eq_neg_of_add_eq_zero_left hcongr
    rw [mul_pow, h1, inv_pow]
    field_simp [hb_ne0]
  have hleg1 : legendreSym ℓ (-1 : ℤ) = 1 := by
    rw [legendreSym.eq_one_iff ℓ]
    · exact ⟨(a : ZMod ℓ) * (b : ZMod ℓ)⁻¹, by rw [← sq, ← hsq]; push_cast; rfl⟩
    · intro h0
      have h1 : ((-1 : ℤ) : ZMod ℓ) = -1 := by push_cast; rfl
      rw [h1] at h0
      have h10 : (1 : ZMod ℓ) = 0 := neg_eq_zero.mp h0
      have hℓ1 : ℓ ∣ 1 := (ZMod.natCast_eq_zero_iff 1 ℓ).mp (by simp [h10])
      have := Nat.le_of_dvd (by decide) hℓ1
      have := hℓp.two_le
      omega
  omega

theorem hipotenusa_no_cuadrada_soporte_compuesto_legendre_D_mod_H_y_cierre_D_cuadrado_c2_8_163 :
    -- (1) Coprimalidad con δ, u+δ, C y ley recíproca Legendre(D / p) = Legendre(2 / p) para todo p | H
    (∀ (u v δ D H d y C : ℕ),
      u % 2 = 1 → 2 ∣ δ → Nat.Coprime u v →
      v = u + 2 * δ → D = u * v → H = (u + δ) ^ 2 + δ ^ 2 → H = d * y ^ 2 → C = 2 * δ * (u + δ) →
      Nat.Coprime H δ ∧ Nat.Coprime H (u + δ) ∧ Nat.Coprime H C ∧ Nat.Coprime d δ ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∣ H →
        legendreSym p (D : ℤ) = legendreSym p 2 ∧
        (p % 8 = 5 → legendreSym p (D : ℤ) = -1 ∧ (∀ M : ℕ, D ≠ M ^ 2))) ∧
      (5 ∣ H → D % 5 = 2 ∨ D % 5 = 3)) ∧
    -- (2) Régimen D = M^2 (u = u0^2, v = v0^2): 4 | δ, todo p | H cumple p ≡ 1 (mod 8), y cotas en u < v < 2 u
    (∀ (u0 v0 u v δ D H d y : ℕ),
      0 < u0 → u0 % 2 = 1 → v0 % 2 = 1 → Nat.Coprime u0 v0 →
      u = u0 ^ 2 → v = v0 ^ 2 → u < v → v = u + 2 * δ → D = u * v →
      H = (u + δ) ^ 2 + δ ^ 2 → H = d * y ^ 2 →
      4 ∣ δ ∧ H % 8 = 1 ∧ d % 8 = 1 ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∣ H → p % 8 = 1) ∧
      (1 < y → 17 ≤ y) ∧
      (v < 2 * u → 5 ≤ u0 ∧ 7 ≤ v0 ∧ 25 ≤ u ∧ 49 ≤ v ∧ 12 ≤ δ ∧ 1225 ≤ D ∧ 1513 ≤ H)) := by
  constructor
  · intro u v δ D H d y C hu_odd hδ_even hcop_uv hv hD hH hH_dy hC
    have hcop_uδ : Nat.Coprime u δ := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
      have hpu : p ∣ u := dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hpδ : p ∣ δ := dvd_trans hpg (Nat.gcd_dvd_right _ _)
      have hpv : p ∣ v := by rw [hv]; exact dvd_add hpu (dvd_mul_of_dvd_right hpδ 2)
      have hp1 : p ∣ 1 := by rw [← hcop_uv.gcd_eq_one]; exact Nat.dvd_gcd hpu hpv
      have := Nat.le_of_dvd (by decide) hp1; have := hp.two_le; omega
    have hcop_ud_δ : Nat.Coprime (u + δ) δ := by
      rw [Nat.coprime_comm, Nat.coprime_add_self_right]; exact hcop_uδ.symm
    have hcop_Hδ : Nat.Coprime H δ := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
      have hpH : p ∣ H := dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hpδ : p ∣ δ := dvd_trans hpg (Nat.gcd_dvd_right _ _)
      have hp_ud2 : p ∣ (u + δ) ^ 2 := by
        have h1 : p ∣ δ ^ 2 := dvd_pow hpδ (by decide)
        have hsub : (u + δ) ^ 2 + δ ^ 2 - δ ^ 2 = (u + δ) ^ 2 := by omega
        rw [hH] at hpH
        rw [← hsub]; exact Nat.dvd_sub hpH h1
      have hp_ud : p ∣ (u + δ) := hp.dvd_of_dvd_pow hp_ud2
      have hp1 : p ∣ 1 := by rw [← hcop_ud_δ.gcd_eq_one]; exact Nat.dvd_gcd hp_ud hpδ
      have := Nat.le_of_dvd (by decide) hp1; have := hp.two_le; omega
    have hcop_Hud : Nat.Coprime H (u + δ) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
      have hpH : p ∣ H := dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hp_ud : p ∣ (u + δ) := dvd_trans hpg (Nat.gcd_dvd_right _ _)
      have hp_δ2 : p ∣ δ ^ 2 := by
        have h1 : p ∣ (u + δ) ^ 2 := dvd_pow hp_ud (by decide)
        have hsub : (u + δ) ^ 2 + δ ^ 2 - (u + δ) ^ 2 = δ ^ 2 := by omega
        rw [hH] at hpH
        rw [← hsub]; exact Nat.dvd_sub hpH h1
      have hpδ : p ∣ δ := hp.dvd_of_dvd_pow hp_δ2
      have hp1 : p ∣ 1 := by rw [← hcop_ud_δ.gcd_eq_one]; exact Nat.dvd_gcd hp_ud hpδ
      have := Nat.le_of_dvd (by decide) hp1; have := hp.two_le; omega
    have hH_odd : H % 2 = 1 := by
      rcases hδ_even with ⟨m, hm⟩
      have h1 : H = (u + 2 * m) ^ 2 + 4 * m ^ 2 := by rw [hH, hm]; ring
      have hu2 : ((u + 2 * m) ^ 2) % 2 = 1 := by
        have : (u + 2 * m) % 2 = 1 := by omega
        rw [sq, Nat.mul_mod, this]
      rw [h1, Nat.add_mod, hu2]; omega
    have hcop_H2 : Nat.Coprime H 2 := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
      have hpH : p ∣ H := dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hp2 : p ∣ 2 := dvd_trans hpg (Nat.gcd_dvd_right _ _)
      have hp_eq2 : p = 2 := by have := Nat.le_of_dvd (by decide) hp2; have := hp.two_le; omega
      subst hp_eq2
      have := Nat.mod_eq_zero_of_dvd hpH; omega
    have hcop_HC : Nat.Coprime H C := by
      rw [hC]; exact (hcop_H2.mul_right hcop_Hδ).mul_right hcop_Hud
    have hcop_dδ : Nat.Coprime d δ := hcop_Hδ.coprime_dvd_left ⟨y ^ 2, hH_dy⟩
    have hH_D2δ : H = D + 2 * δ ^ 2 := by rw [hH, hD, hv]; ring
    have hleg_Dp : ∀ (p : ℕ) [Fact p.Prime], p ∣ H →
        legendreSym p (D : ℤ) = legendreSym p 2 ∧
        (p % 8 = 5 → legendreSym p (D : ℤ) = -1 ∧ (∀ M : ℕ, D ≠ M ^ 2)) := by
      intro p hp hpH
      have hpp : p.Prime := Fact.out
      have hp_ne2 : p ≠ 2 := by
        intro h2; subst h2; have := Nat.mod_eq_zero_of_dvd hpH; omega
      have hp_mod4 : p % 4 = 1 := by
        by_contra hne1
        have hp3 : p % 4 = 3 := by
          have hp_odd : p % 2 = 1 := by
            have := hpp.eq_two_or_odd; rcases this with h2 | h1; exact absurd h2 hp_ne2; exact h1
          omega
        exact no_prime_3mod4_dvd_coprime_sum_sq hcop_ud_δ p hp3 (by rw [← hH]; exact hpH)
      have hneg1 : legendreSym p (-1 : ℤ) = 1 := by
        rw [legendreSym.at_neg_one hp_ne2, ZMod.χ₄_nat_one_mod_four hp_mod4]
      have hδ_ne0 : (δ : ZMod p) ≠ 0 := by
        intro h0
        have hpδ : p ∣ δ := (ZMod.natCast_eq_zero_iff _ _).mp h0
        have hp1 : p ∣ 1 := by rw [← hcop_Hδ.gcd_eq_one]; exact Nat.dvd_gcd hpH hpδ
        have := Nat.le_of_dvd (by decide) hp1; have := hpp.two_le; omega
      have hD_mod : ((D : ℤ) : ZMod p) = ((-1 * 2 * (δ : ℤ) ^ 2 : ℤ) : ZMod p) := by
        have hH0 : (H : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff H p).mpr hpH
        have hcast : (H : ZMod p) = (D : ZMod p) + 2 * (δ : ZMod p) ^ 2 := by
          have : ((H : ℕ) : ZMod p) = ((D + 2 * δ ^ 2 : ℕ) : ZMod p) := by rw [hH_D2δ]
          push_cast at this; exact this
        rw [hH0] at hcast
        push_cast
        linear_combination -hcast
      have hleg_eq : legendreSym p (D : ℤ) = legendreSym p 2 := by
        have h1 : legendreSym p (D : ℤ) = legendreSym p (-1 * 2 * (δ : ℤ) ^ 2) := by
          simp only [legendreSym, hD_mod]
        rw [h1, legendreSym.mul, legendreSym.mul, hneg1, one_mul]
        have hδsq : legendreSym p ((δ : ℤ) ^ 2) = 1 := by
          have hne : (((δ : ℤ) ^ 2 : ℤ) : ZMod p) ≠ 0 := by push_cast; exact pow_ne_zero 2 hδ_ne0
          rw [legendreSym.eq_one_iff p hne]
          exact ⟨(δ : ZMod p), by push_cast; rw [sq]⟩
        rw [hδsq, mul_one]
      refine ⟨hleg_eq, ?_⟩
      intro hp5
      have h2_neg : legendreSym p 2 = -1 := by
        rw [legendreSym.at_two hp_ne2, ZMod.χ₈_nat_mod_eight, hp5]; rfl
      have hD_neg : legendreSym p (D : ℤ) = -1 := by rw [hleg_eq, h2_neg]
      refine ⟨hD_neg, ?_⟩
      intro M hDM
      have hDMz : (D : ℤ) = (M : ℤ) ^ 2 := by exact_mod_cast hDM
      have hM_ne0 : (M : ZMod p) ≠ 0 := by
        intro h0
        have hD0 : ((D : ℤ) : ZMod p) = 0 := by rw [hDMz]; push_cast; rw [h0]; ring
        have := (legendreSym.eq_zero_iff p (D : ℤ)).mpr hD0
        omega
      have hD_one : legendreSym p (D : ℤ) = 1 := by
        have hne : ((D : ℤ) : ZMod p) ≠ 0 := by rw [hDMz]; push_cast; exact pow_ne_zero 2 hM_ne0
        rw [legendreSym.eq_one_iff p hne]
        exact ⟨(M : ZMod p), by rw [hDMz]; push_cast; rw [sq]⟩
      omega
    have hmod5 : 5 ∣ H → D % 5 = 2 ∨ D % 5 = 3 := by
      intro h5H
      have h5_not_δ : ¬ (5 ∣ δ) := by
        intro h5δ
        have h51 : 5 ∣ 1 := by rw [← hcop_Hδ.gcd_eq_one]; exact Nat.dvd_gcd h5H h5δ
        omega
      have hδ2_mod5 : (δ ^ 2) % 5 = 1 ∨ (δ ^ 2) % 5 = 4 := by
        have hm : (δ ^ 2) % 5 = ((δ % 5) * (δ % 5)) % 5 := by rw [sq, Nat.mul_mod]
        have hne0 : δ % 5 ≠ 0 := by intro h0; exact h5_not_δ (Nat.dvd_of_mod_eq_zero h0)
        have h1234 : δ % 5 = 1 ∨ δ % 5 = 2 ∨ δ % 5 = 3 ∨ δ % 5 = 4 := by omega
        rcases h1234 with h | h | h | h <;> rw [h] at hm <;> norm_num at hm <;> omega
      have hH5 : H % 5 = 0 := Nat.mod_eq_zero_of_dvd h5H
      have hadd : (D + 2 * δ ^ 2) % 5 = 0 := by rw [← hH_D2δ]; exact hH5
      rcases hδ2_mod5 with h | h <;> omega
    exact ⟨hcop_Hδ, hcop_Hud, hcop_HC, hcop_dδ, hleg_Dp, hmod5⟩
  · intro u0 v0 u v δ D H d y hu0 hu0_odd hv0_odd hcop0 hu hv huv hv_eq hD hH hH_dy
    have hu_mod8 : u % 8 = 1 := by
      rw [hu]; have hm : (u0 ^ 2) % 8 = ((u0 % 8) * (u0 % 8)) % 8 := by rw [sq, Nat.mul_mod]
      have h1357 : u0 % 8 = 1 ∨ u0 % 8 = 3 ∨ u0 % 8 = 5 ∨ u0 % 8 = 7 := by omega
      rcases h1357 with h | h | h | h <;> rw [h] at hm <;> norm_num at hm <;> exact hm
    have hv_mod8 : v % 8 = 1 := by
      rw [hv]; have hm : (v0 ^ 2) % 8 = ((v0 % 8) * (v0 % 8)) % 8 := by rw [sq, Nat.mul_mod]
      have h1357 : v0 % 8 = 1 ∨ v0 % 8 = 3 ∨ v0 % 8 = 5 ∨ v0 % 8 = 7 := by omega
      rcases h1357 with h | h | h | h <;> rw [h] at hm <;> norm_num at hm <;> exact hm
    have h4δ : 4 ∣ δ := by omega
    rcases h4δ with ⟨k, hk⟩
    have hH8 : H % 8 = 1 := by
      have hud_odd : (u + δ) % 2 = 1 := by omega
      have hud_sq8 : ((u + δ) ^ 2) % 8 = 1 := by
        have hm : ((u + δ) ^ 2) % 8 = (((u + δ) % 8) * ((u + δ) % 8)) % 8 := by rw [sq, Nat.mul_mod]
        have h1357 : (u + δ) % 8 = 1 ∨ (u + δ) % 8 = 3 ∨ (u + δ) % 8 = 5 ∨ (u + δ) % 8 = 7 := by omega
        rcases h1357 with h | h | h | h <;> rw [h] at hm <;> norm_num at hm <;> exact hm
      have hδ_sq : δ ^ 2 = 8 * (2 * k ^ 2) := by rw [hk]; ring
      rw [hH, hδ_sq, Nat.add_mod, hud_sq8]; omega
    have hy_odd : y % 2 = 1 := by
      by_contra hev
      have hy0 : y % 2 = 0 := by omega
      have hy2 : (y ^ 2) % 2 = 0 := by rw [sq, Nat.mul_mod, hy0]
      have : H % 2 = 0 := by rw [hH_dy, Nat.mul_mod, hy2]; norm_num
      omega
    have hd8 : d % 8 = 1 := by
      have hy2_8 : (y ^ 2) % 8 = 1 := by
        have hm : (y ^ 2) % 8 = ((y % 8) * (y % 8)) % 8 := by rw [sq, Nat.mul_mod]
        have h1357 : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
        rcases h1357 with h | h | h | h <;> rw [h] at hm <;> norm_num at hm <;> exact hm
      have : H % 8 = ((d % 8) * ((y ^ 2) % 8)) % 8 := by rw [hH_dy, Nat.mul_mod]
      rw [hy2_8, mul_one, Nat.mod_mod] at this; omega
    have hcop_uv : Nat.Coprime u v := by rw [hu, hv]; exact (hcop0.pow_left 2).pow_right 2
    have hcop_uδ : Nat.Coprime u δ := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
      have hpu : p ∣ u := dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hpδ : p ∣ δ := dvd_trans hpg (Nat.gcd_dvd_right _ _)
      have hpv : p ∣ v := by rw [hv_eq]; exact dvd_add hpu (dvd_mul_of_dvd_right hpδ 2)
      have hp1 : p ∣ 1 := by rw [← hcop_uv.gcd_eq_one]; exact Nat.dvd_gcd hpu hpv
      have := Nat.le_of_dvd (by decide) hp1; have := hp.two_le; omega
    have hcop_ud_δ : Nat.Coprime (u + δ) δ := by
      rw [Nat.coprime_comm, Nat.coprime_add_self_right]; exact hcop_uδ.symm
    have hcop_Hδ : Nat.Coprime H δ := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
      have hpH : p ∣ H := dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hpδ : p ∣ δ := dvd_trans hpg (Nat.gcd_dvd_right _ _)
      have hp_ud2 : p ∣ (u + δ) ^ 2 := by
        have h1 : p ∣ δ ^ 2 := dvd_pow hpδ (by decide)
        have hsub : (u + δ) ^ 2 + δ ^ 2 - δ ^ 2 = (u + δ) ^ 2 := by omega
        rw [hH] at hpH; rw [← hsub]; exact Nat.dvd_sub hpH h1
      have hp_ud : p ∣ (u + δ) := hp.dvd_of_dvd_pow hp_ud2
      have hp1 : p ∣ 1 := by rw [← hcop_ud_δ.gcd_eq_one]; exact Nat.dvd_gcd hp_ud hpδ
      have := Nat.le_of_dvd (by decide) hp1; have := hp.two_le; omega
    have hD_sq : D = (u0 * v0) ^ 2 := by rw [hD, hu, hv]; ring
    have hH_D2δ : H = D + 2 * δ ^ 2 := by rw [hH, hD, hv_eq]; ring
    have hp_1mod8 : ∀ (p : ℕ) [Fact p.Prime], p ∣ H → p % 8 = 1 := by
      intro p hp hpH
      have hpp : p.Prime := Fact.out
      have hp_ne2 : p ≠ 2 := by intro h2; subst h2; have := Nat.mod_eq_zero_of_dvd hpH; omega
      have hp_odd : p % 2 = 1 := by
        rcases hpp.eq_two_or_odd with h2 | h1; exact absurd h2 hp_ne2; exact h1
      have hp_mod4 : p % 4 = 1 := by
        by_contra hne1
        have hp3 : p % 4 = 3 := by omega
        exact no_prime_3mod4_dvd_coprime_sum_sq hcop_ud_δ p hp3 (by rw [← hH]; exact hpH)
      have hneg1 : legendreSym p (-1 : ℤ) = 1 := by
        rw [legendreSym.at_neg_one hp_ne2, ZMod.χ₄_nat_one_mod_four hp_mod4]
      have hδ_ne0 : (δ : ZMod p) ≠ 0 := by
        intro h0
        have hpδ : p ∣ δ := (ZMod.natCast_eq_zero_iff _ _).mp h0
        have hp1 : p ∣ 1 := by rw [← hcop_Hδ.gcd_eq_one]; exact Nat.dvd_gcd hpH hpδ
        have := Nat.le_of_dvd (by decide) hp1; have := hpp.two_le; omega
      have hD_mod : ((D : ℤ) : ZMod p) = ((-1 * 2 * (δ : ℤ) ^ 2 : ℤ) : ZMod p) := by
        have hH0 : (H : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff H p).mpr hpH
        have hcast : (H : ZMod p) = (D : ZMod p) + 2 * (δ : ZMod p) ^ 2 := by
          have : ((H : ℕ) : ZMod p) = ((D + 2 * δ ^ 2 : ℕ) : ZMod p) := by rw [hH_D2δ]
          push_cast at this; exact this
        rw [hH0] at hcast; push_cast; linear_combination -hcast
      have hleg_eq : legendreSym p (D : ℤ) = legendreSym p 2 := by
        have h1 : legendreSym p (D : ℤ) = legendreSym p (-1 * 2 * (δ : ℤ) ^ 2) := by
          simp only [legendreSym, hD_mod]
        rw [h1, legendreSym.mul, legendreSym.mul, hneg1, one_mul]
        have hδsq : legendreSym p ((δ : ℤ) ^ 2) = 1 := by
          have hne : (((δ : ℤ) ^ 2 : ℤ) : ZMod p) ≠ 0 := by push_cast; exact pow_ne_zero 2 hδ_ne0
          rw [legendreSym.eq_one_iff p hne]
          exact ⟨(δ : ZMod p), by push_cast; rw [sq]⟩
        rw [hδsq, mul_one]
      by_contra hne8
      have hp5 : p % 8 = 5 := by omega
      have h2_neg : legendreSym p 2 = -1 := by
        rw [legendreSym.at_two hp_ne2, ZMod.χ₈_nat_mod_eight, hp5]; rfl
      have hD_neg : legendreSym p (D : ℤ) = -1 := by rw [hleg_eq, h2_neg]
      have hDz : (D : ℤ) = ((u0 * v0 : ℕ) : ℤ) ^ 2 := by exact_mod_cast hD_sq
      have hM_ne0 : ((u0 * v0 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hD0 : ((D : ℤ) : ZMod p) = 0 := by
          rw [hDz]; push_cast; push_cast at h0; rw [h0]; ring
        have := (legendreSym.eq_zero_iff p (D : ℤ)).mpr hD0
        omega
      have hD_one : legendreSym p (D : ℤ) = 1 := by
        have hne : ((D : ℤ) : ZMod p) ≠ 0 := by
          rw [hDz]; push_cast; push_cast at hM_ne0; exact pow_ne_zero 2 hM_ne0
        rw [legendreSym.eq_one_iff p hne]
        exact ⟨((u0 * v0 : ℕ) : ZMod p), by rw [hDz]; push_cast; ring⟩
      omega
    have hy17 : 1 < y → 17 ≤ y := by
      intro hy1
      obtain ⟨p, hpp, hpy⟩ := Nat.exists_prime_and_dvd (by omega : y ≠ 1)
      have : Fact p.Prime := ⟨hpp⟩
      have hpH : p ∣ H := dvd_trans hpy ⟨d * y, by rw [hH_dy]; ring⟩
      have hp8 : p % 8 = 1 := hp_1mod8 p hpH
      have hp17 : 17 ≤ p := by
        have hp_ge2 := hpp.two_le
        have hp_ne9 : p ≠ 9 := by intro h9; subst h9; exact absurd hpp (by decide)
        omega
      have hle := Nat.le_of_dvd (by omega) hpy
      omega
    have hfranja : v < 2 * u → 5 ≤ u0 ∧ 7 ≤ v0 ∧ 25 ≤ u ∧ 49 ≤ v ∧ 12 ≤ δ ∧ 1225 ≤ D ∧ 1513 ≤ H := by
      intro hv2u
      have hu0_lt_v0 : u0 < v0 := by
        by_contra hle
        have : v0 ≤ u0 := Nat.le_of_not_gt hle
        have := Nat.pow_le_pow_left this 2
        omega
      have hv0_ge : u0 + 2 ≤ v0 := by omega
      have hv_ge : (u0 + 2) ^ 2 ≤ v := by rw [hv]; exact Nat.pow_le_pow_left hv0_ge 2
      have hsq_lt : (u0 + 2) ^ 2 < 2 * u0 ^ 2 := by rw [← hu]; omega
      have hu0_5 : 5 ≤ u0 := by
        by_contra hlt
        have : u0 = 1 ∨ u0 = 3 := by omega
        rcases this with rfl | rfl <;> norm_num at hsq_lt
      have hv0_7 : 7 ≤ v0 := by omega
      have hu25 : 25 ≤ u := by rw [hu]; have := Nat.pow_le_pow_left hu0_5 2; norm_num at this; exact this
      have hv49 : 49 ≤ v := by rw [hv]; have := Nat.pow_le_pow_left hv0_7 2; norm_num at this; exact this
      have hδ12 : 12 ≤ δ := by
        have hdiff : v0 ^ 2 - u0 ^ 2 ≥ (u0 + 2) ^ 2 - u0 ^ 2 := by omega
        have hexp : (u0 + 2) ^ 2 = u0 ^ 2 + 4 * u0 + 4 := by ring
        omega
      have hD1225 : 1225 ≤ D := by rw [hD]; exact Nat.mul_le_mul hu25 hv49
      have hH1513 : 1513 ≤ H := by
        have h1 : 1225 + 2 * 12 ^ 2 ≤ D + 2 * δ ^ 2 := by
          have hδ2 := Nat.pow_le_pow_left hδ12 2
          omega
        omega
      exact ⟨hu0_5, hv0_7, hu25, hv49, hδ12, hD1225, hH1513⟩
    exact ⟨⟨k, hk⟩, hH8, hd8, hp_1mod8, hy17, hfranja⟩

/-! ### 9. Teorema #197 — `unicidad_en_ventana` (Sección 8.27) -/

theorem unicidad_en_ventana (L A B F h k : ℤ)
    (hcop : IsCoprime L A) (hlen : 12 * F ≤ L)
    (h1 : -6 * F < h ∧ h < 6 * F) (h2 : -6 * F < k ∧ k < 6 * F)
    (hd1 : L ∣ B + A * h) (hd2 : L ∣ B + A * k) : h = k := by
  have hd : L ∣ A * (h - k) := by
    convert dvd_sub hd1 hd2 using 1 <;> ring
  have diff : L ∣ h - k := hcop.dvd_of_dvd_mul_left hd
  rcases lt_trichotomy h k with hl | he | hl
  · have hn : L ∣ k - h := by simpa using (dvd_neg.mpr diff : L ∣ -(h - k))
    have := Int.le_of_dvd (by omega : 0 < k - h) hn
    omega
  · exact he
  · have := Int.le_of_dvd (by omega : 0 < h - k) diff
    omega

#print axioms cierre_SC10_sp_neg_sq_neg_kq_par
#print axioms criterio_ordenado_reciproco
#print axioms f1_10
#print axioms c5101_3
#print axioms cota_34_a_sq_le_F_sq
#print axioms no_2_mul_sq_29
#print axioms cota_universal_A1_y_h_global_c2
#print axioms hipotenusa_no_cuadrada_soporte_compuesto_legendre_D_mod_H_y_cierre_D_cuadrado_c2_8_163
#print axioms unicidad_en_ventana

end CuadradosMagicos3x3.Bloque02MILO
