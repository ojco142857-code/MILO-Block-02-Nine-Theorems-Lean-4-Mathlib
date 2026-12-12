import Bloque02MILO

/-!
# Bloque 02 de MILO — Verificación extendida, testigos aritméticos y Teorema Maestro
Reúne los nueve teoremas del Bloque 02 (`#1367, #2, #977, #392, #782, #1172, #587, #1562, #197`)
en su orden exacto junto con sus testigos aritméticos verificados en Lean 4.36.0 + Mathlib.
-/

namespace CuadradosMagicos3x3.Bloque02MILO

theorem testigos_aritmeticos_bloque02_milo :
    -- #1367: 995328 < 32^4 y 12 * 31 < 625 = 5^4
    ((995328 : ℕ) < 32 ^ 4 ∧ 12 * 31 < 5 ^ 4) ∧
    -- #2: testigo recíproco (d1=3, d2=4, d3=7, d4=10) -> (x=3, y=7)
    (∃ x y : ℤ, 0 < x ∧ x < y ∧ ((3 = x ∧ 4 = y - x) ∨ (3 = y - x ∧ 4 = x)) ∧ 7 = y ∧ 10 = x + y) ∧
    -- #977: fronteras g(99)=61561 y g(109)=65741 (0 múltiplos de 17 en [99,109])
    ((83521 + (2 * 99 + 1) ^ 2) / 2 = 61561 ∧ (83521 + (2 * 109 + 1) ^ 2) / 2 = 65741) ∧
    -- #392: 425 = 5 * 85 y tramo [255, 339]
    (255 + 84 = 339 ∧ 5 * 85 = 425) ∧
    -- #782: testigo b^2 = F^2 - 34 a^2 con (b, F, a) = (1, 35, 6) -> 34 * 36 = 1224 <= 1225
    ((1 : ℤ) ^ 2 = 35 ^ 2 - 34 * 6 ^ 2 ∧ 34 * (6 : ℤ) ^ 2 ≤ 35 ^ 2) ∧
    -- #1172: en ZMod 29, 1 es cuadrado y 2*1 no es cuadrado
    (IsSquare (1 : ZMod 29) ∧ ¬ IsSquare ((2 : ZMod 29) * 1)) ∧
    -- #587: testigo c=1, h=5, A1=11, KA=1, w0m2=15, F4Qz02=4, F2Q2=1 -> |A1| < 16 y c*h < 16
    ((-16 : ℤ) < 11 ∧ (11 : ℤ) < 16 ∧ (1 : ℤ) * 5 < 16) ∧
    -- #1562: testigo D = 5^2 * 7^2 = 1225, δ = 12, H = 37^2 + 12^2 = 1513 = 17 * 89 (todos p ≡ 1 mod 8)
    ((25 : ℕ) * 49 = 1225 ∧ (25 + 12) ^ 2 + 12 ^ 2 = 1513 ∧ 1513 = 17 * 89) ∧
    -- #197: testigo unicidad en ventana L=61, F=5 (60 <= 61), A=7 coprimo con 61 (3*61 - 26*7 = 1)
    (IsCoprime (61 : ℤ) 7 ∧ 12 * (5 : ℤ) ≤ 61) := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, ?_, by decide, by decide, ?_⟩
  · exact criterio_ordenado_reciproco 3 4 7 10 (by decide) (by decide) rfl (Or.inl rfl)
  · exact ⟨⟨1, by decide⟩, no_2_mul_sq_29 1 ⟨1, by decide⟩ (by decide)⟩
  · exact ⟨⟨3, -26, by norm_num⟩, by decide⟩

theorem teorema_maestro_bloque02_9_teoremas_milo :
    -- 1. #1367
    (∀ {p q r kp n c F G W d1 d2 : ℕ},
      p.Prime → 5 ≤ p → 5 ≤ q → 1 ≤ n → 0 < d1 → 0 < d2 →
      ¬ (p ∣ q) → ¬ (p ∣ r) →
      F = p ^ (2 * kp) → G = q ^ (4 * n) → W = r ^ (2 * c) →
      d1 ^ 2 + d2 ^ 2 = q ^ (2 * n) * r ^ (2 * c) →
      (F ∣ d1 ∨ F ∣ d2) → W ^ 2 < 36 * F * G ^ 2 → G < 12 * F → False) ∧
    -- 2. #2
    (∀ d1 d2 d3 d4 : ℤ, 0 < d1 → d1 < d2 → d3 = d1 + d2 → (d4 - d3 = d1 ∨ d4 - d3 = d2) →
      ∃ x y : ℤ, 0 < x ∧ x < y ∧ ((d1 = x ∧ d2 = y - x) ∨ (d1 = y - x ∧ d2 = x)) ∧ d3 = y ∧ d4 = x + y) ∧
    -- 3. #977
    (f1Libre 99 11 = true) ∧
    -- 4. #392
    (∀ r : Fin 85, check5101Prop (255 + r.val)) ∧
    -- 5. #782
    (∀ b F a : ℤ, b ^ 2 = F ^ 2 - 34 * a ^ 2 → 34 * a ^ 2 ≤ F ^ 2) ∧
    -- 6. #1172
    (∀ n : ZMod 29, IsSquare n → n ≠ 0 → ¬ IsSquare ((2 : ZMod 29) * n)) ∧
    -- 7. #587
    (∀ A1 KA h c w0m2 F4Qz02 F2Q2 : ℤ,
      0 < c → IsCoprime h c → KA ≠ 0 →
      (0 < w0m2 ∧ w0m2 < 16 * F2Q2) → (0 < F4Qz02 ∧ F4Qz02 < F2Q2) →
      A1 * KA = w0m2 - F4Qz02 → w0m2 ≠ F4Qz02 →
      h ∣ w0m2 - F4Qz02 → c ∣ w0m2 - F4Qz02 →
      -16 * F2Q2 < A1 ∧ A1 < 16 * F2Q2 ∧ c * h < 16 * F2Q2) ∧
    -- 8. #1562
    ((∀ (u v δ D H d y C : ℕ),
      u % 2 = 1 → 2 ∣ δ → Nat.Coprime u v →
      v = u + 2 * δ → D = u * v → H = (u + δ) ^ 2 + δ ^ 2 → H = d * y ^ 2 → C = 2 * δ * (u + δ) →
      Nat.Coprime H δ ∧ Nat.Coprime H (u + δ) ∧ Nat.Coprime H C ∧ Nat.Coprime d δ ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∣ H →
        legendreSym p (D : ℤ) = legendreSym p 2 ∧
        (p % 8 = 5 → legendreSym p (D : ℤ) = -1 ∧ (∀ M : ℕ, D ≠ M ^ 2))) ∧
      (5 ∣ H → D % 5 = 2 ∨ D % 5 = 3)) ∧
     (∀ (u0 v0 u v δ D H d y : ℕ),
      0 < u0 → u0 % 2 = 1 → v0 % 2 = 1 → Nat.Coprime u0 v0 →
      u = u0 ^ 2 → v = v0 ^ 2 → u < v → v = u + 2 * δ → D = u * v →
      H = (u + δ) ^ 2 + δ ^ 2 → H = d * y ^ 2 →
      4 ∣ δ ∧ H % 8 = 1 ∧ d % 8 = 1 ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∣ H → p % 8 = 1) ∧
      (1 < y → 17 ≤ y) ∧
      (v < 2 * u → 5 ≤ u0 ∧ 7 ≤ v0 ∧ 25 ≤ u ∧ 49 ≤ v ∧ 12 ≤ δ ∧ 1225 ≤ D ∧ 1513 ≤ H))) ∧
    -- 9. #197
    (∀ L A B F h k : ℤ,
      IsCoprime L A → 12 * F ≤ L →
      (-6 * F < h ∧ h < 6 * F) → (-6 * F < k ∧ k < 6 * F) →
      L ∣ B + A * h → L ∣ B + A * k → h = k) := by
  exact ⟨fun hp hp5 hq5 hn hd1 hd2 hnpq hnpr hF hG hW hnorm hdivF hW2 hGF =>
          cierre_SC10_sp_neg_sq_neg_kq_par hp hp5 hq5 hn hd1 hd2 hnpq hnpr hF hG hW hnorm hdivF hW2 hGF,
         criterio_ordenado_reciproco,
         f1_10,
         c5101_3,
         cota_34_a_sq_le_F_sq,
         no_2_mul_sq_29,
         cota_universal_A1_y_h_global_c2,
         hipotenusa_no_cuadrada_soporte_compuesto_legendre_D_mod_H_y_cierre_D_cuadrado_c2_8_163,
         unicidad_en_ventana⟩

#print axioms testigos_aritmeticos_bloque02_milo
#print axioms teorema_maestro_bloque02_9_teoremas_milo

end CuadradosMagicos3x3.Bloque02MILO
