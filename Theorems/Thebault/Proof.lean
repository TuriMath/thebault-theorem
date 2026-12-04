import Theorems.Thebault.Equiv

namespace TuriMath.Thebault.Proof

open TuriMath.Thebault

/-- Step 1: from the two tangency conditions of a circle `(P, r)` in the angle `C D A`
(normalised frame `D = 0`, `C = (n, 0)`, `A = (p, q)`, `q > 0`), the centre is `(e, r)` with
`0 ≤ e ≤ n` and `r q = e (d - p)`, where `d = |DA|`. -/
lemma tangent_data (n p q d r : ℝ) (hn : 0 < n) (hq : 0 < q) (hd0 : 0 < d)
    (hd : d ^ 2 = p ^ 2 + q ^ 2) (hr : 0 < r) (P E F : ℝ × ℝ)
    (hE : B.TouchesSegAt P r (0, 0) (n, 0) E) (hF : B.TouchesSegAt P r (0, 0) (p, q) F) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ n ∧ P = (e, r) ∧ r * q = e * (d - p) := by
  obtain ⟨⟨t, ht0, ht1, hEt⟩, hE2, hE3⟩ := hE
  obtain ⟨⟨u, hu0, hu1, hFu⟩, hF2, hF3⟩ := hF
  obtain ⟨P1, P2⟩ := P
  obtain ⟨E1, E2⟩ := E
  obtain ⟨F1, F2⟩ := F
  simp only [Prod.mk.injEq] at hEt hFu
  obtain ⟨rfl, rfl⟩ := hEt
  obtain ⟨rfl, rfl⟩ := hFu
  simp only [B.sqDist] at hE2 hF2
  simp only at hE3 hF3
  have hP1 : P1 = t * n := by nlinarith
  subst hP1
  have hP2 : P2 ^ 2 = r ^ 2 := by nlinarith
  have hdp : p < d := by nlinarith
  have he : t * n = u * d := by
    have h1 : (t * n) ^ 2 = (u * d) ^ 2 := by
      linear_combination hF2 + 2 * u * hF3 - hP2 - u ^ 2 * hd
    exact (sq_eq_sq₀ (by positivity) (by positivity)).1 h1
  have hP2q : P2 * q = t * n * (d - p) := by nlinarith
  have hP2r : P2 = r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hP2 with h | h
    · exact h
    · exfalso
      have : 0 ≤ t * n * (d - p) := by
        have := mul_nonneg ht0 hn.le
        exact mul_nonneg this (by linarith)
      nlinarith
  subst hP2r
  exact ⟨t * n, by positivity, by nlinarith, rfl, hP2q⟩

/-- Step 2: the circumcentre and circumradius in the normalised frame. -/
lemma circ_data (m n p q b g R : ℝ) (hm : 0 < m) (hn : 0 < n) (hq : 0 < q) (hb0 : 0 < b)
    (hb : b ^ 2 = (p - n) ^ 2 + q ^ 2) (hg0 : 0 < g) (hg : g ^ 2 = (p + m) ^ 2 + q ^ 2)
    (hR : 0 < R) (O : ℝ × ℝ) (hOA : B.sqDist O (p, q) = R ^ 2)
    (hOB : B.sqDist O (-m, 0) = R ^ 2) (hOC : B.sqDist O (n, 0) = R ^ 2) :
    O = ((n - m) / 2, (p ^ 2 + q ^ 2 - p * (n - m) - m * n) / (2 * q)) ∧ R = b * g / (2 * q) := by
  obtain ⟨O1, O2⟩ := O
  simp only [B.sqDist] at hOA hOB hOC
  have h1 : O1 = (n - m) / 2 := by
    have : (m + n) * (2 * O1 + m - n) = 0 := by linear_combination hOB - hOC
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have h2 : O2 = (p ^ 2 + q ^ 2 - p * (n - m) - m * n) / (2 * q) := by
    rw [eq_div_iff (by positivity)]
    subst h1
    nlinarith
  refine ⟨by rw [h1, h2], ?_⟩
  have hR2 : R ^ 2 = (b * g / (2 * q)) ^ 2 := by
    rw [← hOC, h1, h2]
    field_simp
    have : b ^ 2 * g ^ 2 = ((p - n) ^ 2 + q ^ 2) * ((p + m) ^ 2 + q ^ 2) := by rw [hb, hg]
    rw [this]; ring
  exact (sq_eq_sq₀ hR.le (by positivity)).1 hR2

/-- The key identity behind Sawayama's lemma (the contact point `E` of the circle in angle `CDA`
is at `x = N0 / S`). -/
lemma J1 (m n p q d b g : ℝ) (hd : d ^ 2 = p ^ 2 + q ^ 2) (hb : b ^ 2 = (p - n) ^ 2 + q ^ 2)
    (hg : g ^ 2 = (p + m) ^ 2 + q ^ 2) :
    q ^ 2 * (((m + n) * d - b * m + g * n) + m * (m + n + b + g)) *
        (((m + n) * d - b * m + g * n) - n * (m + n + b + g)) =
      ((m + n) * d - b * m + g * n) * (d - p) * (m + n + b + g) *
        (p ^ 2 + q ^ 2 - p * (n - m) - m * n - b * g) := by
  linear_combination (b^2*g*(m + n) + b*g^2*(m + n) + b*g*(m^2 + 2*m*n + n^2) + b*(m^2*n - m^2*p + m*n^2 - m*p^2 - m*q^2 + n^2*p - n*p^2 - n*q^2) + g*(m^2*n - m^2*p + m*n^2 - m*p^2 - m*q^2 + n^2*p - n*p^2 - n*q^2) + m^3*n - m^3*p + 2*m^2*n^2 - m^2*n*p - m^2*p^2 + m*n^3 + m*n^2*p - 2*m*n*p^2 + n^3*p - n^2*p^2) * hd + (-b*d*g*m + b*g*m*p + d*g^2*(-m + n) + d*g*(-m^2 - m*n - m*p - n*p) + d*(-m^2*n + m^2*p - m*n*p + m*p^2 + m*q^2) + g^2*(m*p - n*p) + g*(m^2*p + m*n*p + m*p^2 + m*q^2 + n*p^2 + n*q^2) + m^2*n*p - m^2*p^2 + m*n*p^2 - m*p^3 - m*p*q^2) * hb + (b*d*g*n + b*d*(m*n - m*p + n^2 - n*p) - b*g*n*p + b*(-m*n*p + m*p^2 + m*q^2 - n^2*p + n*p^2 + n*q^2) + d*(m*n*p - m*p^2 - m*q^2 + n^3 - n^2*p) - m*n*p^2 + m*p^3 + m*p*q^2 - n^3*p + n^2*p^2) * hg

/-- The final collinearity identity. -/
lemma J2 (m n p q d : ℝ) (hd : d ^ 2 = p ^ 2 + q ^ 2) (b g : ℝ) :
    (((m + n) * p - b * m + g * n) - ((m + n) * d - b * m + g * n)) *
        (((m + n) * d - g * n + b * m) * (d + p) - ((m + n) * d - b * m + g * n) * (d - p)) +
      ((m + n) * q ^ 2 - ((m + n) * d - b * m + g * n) * (d - p)) *
        (((m + n) * d - g * n + b * m) + ((m + n) * d - b * m + g * n)) = 0 := by
  linear_combination (-2 * (m + n) ^ 2 * d) * hd

lemma N0_pos (m n p q d b g : ℝ) (hm : 0 < m) (hn : 0 < n) (hq : 0 < q) (hd0 : 0 < d)
    (hd : d ^ 2 = p ^ 2 + q ^ 2) (hb0 : 0 < b) (hb : b ^ 2 = (p - n) ^ 2 + q ^ 2)
    (hg0 : 0 < g) (hg : g ^ 2 = (p + m) ^ 2 + q ^ 2) :
    0 < (m + n) * d - b * m + g * n := by
  have hq2 := mul_pos hq hq
  have hp1 : -p ≤ d := by
    by_contra h; push Not at h; nlinarith
  have hβ : b ≤ d + n := by
    have : b ^ 2 ≤ (d + n) ^ 2 := by nlinarith [mul_pos hn hd0, mul_nonneg hn.le (by linarith : 0 ≤ d + p)]
    exact (sq_le_sq₀ hb0.le (by positivity)).1 this
  have hg1 : p + m < g := by
    by_contra h; push Not at h
    have : 0 ≤ p + m := by linarith
    nlinarith
  have hγ : 0 < d + g - m := by linarith
  nlinarith [mul_pos hn hγ, mul_le_mul_of_nonneg_left hβ hm.le]

/-- Step 3 (Sawayama): the circle in the angle `C D A` has centre `(N0 / S, N0 (d - p) / (S q))`. -/
lemma half (m n p q d b g : ℝ) (hm : 0 < m) (hn : 0 < n) (hq : 0 < q) (hd0 : 0 < d)
    (hd : d ^ 2 = p ^ 2 + q ^ 2) (hb0 : 0 < b) (hb : b ^ 2 = (p - n) ^ 2 + q ^ 2)
    (hg0 : 0 < g) (hg : g ^ 2 = (p + m) ^ 2 + q ^ 2)
    (O P E F : ℝ × ℝ) (R r : ℝ) (hR : 0 < R) (hr : 0 < r)
    (hOA : B.sqDist O (p, q) = R ^ 2) (hOB : B.sqDist O (-m, 0) = R ^ 2)
    (hOC : B.sqDist O (n, 0) = R ^ 2)
    (hE : B.TouchesSegAt P r (0, 0) (n, 0) E) (hF : B.TouchesSegAt P r (0, 0) (p, q) F)
    (hT : B.TouchesCircle O R P r) :
    P = (((m + n) * d - b * m + g * n) / (m + n + b + g),
      ((m + n) * d - b * m + g * n) * (d - p) / ((m + n + b + g) * q)) := by
  obtain ⟨e, he0, hen, hP, hrq⟩ := tangent_data n p q d r hn hq hd0 hd hr P E F hE hF
  obtain ⟨hO, hRdef⟩ := circ_data m n p q b g R hm hn hq hb0 hb hg0 hg hR O hOA hOB hOC
  set K := (p ^ 2 + q ^ 2 - p * (n - m) - m * n) / (2 * q) with hK
  have hdp : 0 < d - p := by nlinarith
  have hRK : R ^ 2 = ((m + n) / 2) ^ 2 + K ^ 2 := by
    rw [← hOC, hO]; simp only [B.sqDist]; ring
  have hRK' : 0 < R + K ∧ 0 < R - K := by
    constructor <;> nlinarith [sq_nonneg (m + n), mul_pos hm hn]
  -- the circle equation
  have hcirc : (e + m) * (e - n) = 2 * r * (K - R) := by
    rcases hT with h | h
    · exfalso
      rw [hO, hP] at h
      simp only [B.sqDist] at h
      have h2 : (e + m) * (e - n) = 2 * r * (K + R) := by linear_combination h + hRK
      have h3 : (e + m) * (e - n) ≤ 0 := by nlinarith
      nlinarith [mul_pos hr hRK'.1]
    · rw [hO, hP] at h
      simp only [B.sqDist] at h
      linear_combination h + hRK
  -- the candidate
  set S := m + n + b + g with hS
  set N0 := (m + n) * d - b * m + g * n with hN0
  have hSpos : 0 < S := by positivity
  have hN0pos : 0 < N0 := N0_pos m n p q d b g hm hn hq hd0 hd hb0 hb hg0 hg
  set e0 := N0 / S with he0def
  set r0 := N0 * (d - p) / (S * q) with hr0def
  have hr0pos : 0 < r0 := by positivity
  set κ := q / (d - p) with hκ
  have hκpos : 0 < κ := by positivity
  have he : e = r * κ := by
    rw [hκ]; field_simp; linarith
  have he0κ : e0 = r0 * κ := by
    rw [he0def, hr0def, hκ]; field_simp
  have hcirc0 : (e0 + m) * (e0 - n) = 2 * r0 * (K - R) := by
    have := J1 m n p q d b g hd hb hg
    rw [hRdef, hK, he0def, hr0def]
    field_simp
    linear_combination this
  -- uniqueness of the positive root
  have hrr0 : r = r0 := by
    by_contra hne
    have h1 : (e + m) * (e - n) - 2 * r * (K - R) = 0 := by linarith
    have h2 : (e0 + m) * (e0 - n) - 2 * r0 * (K - R) = 0 := by linarith
    rw [he] at h1
    rw [he0κ] at h2
    have h3 : (r - r0) * (κ ^ 2 * (r + r0) + ((m - n) * κ - 2 * (K - R))) = 0 := by
      linear_combination h1 - h2
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne)
    have h5 : κ ^ 2 * r * r0 + m * n = 0 := by linear_combination r * h4 - h1
    have h6 : 0 < κ ^ 2 * r * r0 := by positivity
    have h7 := mul_pos hm hn
    linarith
  rw [hP, hrr0, he, hrr0, ← he0κ]

/-- Reflection in the `y`-axis. -/
def refl (X : ℝ × ℝ) : ℝ × ℝ := (-X.1, X.2)

lemma sqDist_refl (X Y : ℝ × ℝ) : B.sqDist (refl X) (refl Y) = B.sqDist X Y := by
  simp only [B.sqDist, refl]; ring

lemma touch_refl {P : ℝ × ℝ} {r : ℝ} {D X T : ℝ × ℝ} (h : B.TouchesSegAt P r D X T) :
    B.TouchesSegAt (refl P) r (refl D) (refl X) (refl T) := by
  obtain ⟨⟨t, ht0, ht1, hT⟩, h2, h3⟩ := h
  refine ⟨⟨t, ht0, ht1, ?_⟩, ?_, ?_⟩
  · simp only [refl, hT]; ext <;> simp <;> ring
  · rw [sqDist_refl]; exact h2
  · simp only [refl]; linear_combination h3

lemma touchCircle_refl {O P : ℝ × ℝ} {R r : ℝ} (h : B.TouchesCircle O R P r) :
    B.TouchesCircle (refl O) R (refl P) r := by
  unfold B.TouchesCircle at *
  simpa only [sqDist_refl] using h

lemma incenter_normal (m n p q b g : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hb : b = √((p - n) ^ 2 + q ^ 2)) (hg : g = √((p + m) ^ 2 + q ^ 2)) :
    B.incenter (p, q) (-m, 0) (n, 0) =
      (((m + n) * p - b * m + g * n) / (m + n + b + g), (m + n) * q / (m + n + b + g)) := by
  have h1 : B.edist' (-m, 0) (n, 0) = m + n := by
    unfold B.edist' B.sqDist
    rw [show (-m - n) ^ 2 + (0 - 0) ^ 2 = (m + n) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have h2 : B.edist' (n, 0) (p, q) = b := by
    unfold B.edist' B.sqDist
    rw [hb]; congr 1; ring
  have h3 : B.edist' (p, q) (-m, 0) = g := by
    unfold B.edist' B.sqDist
    rw [hg]; congr 1; ring
  simp only [B.incenter, h1, h2, h3]
  ext <;> simp <;> ring

/-- The normalised theorem: `D = (0,0)`, `B = (-m,0)`, `C = (n,0)`, `A = (p,q)` with `q > 0`. -/
lemma core (m n p q : ℝ) (hm : 0 < m) (hn : 0 < n) (hq : 0 < q)
    (O P Q E F G H : ℝ × ℝ) (R r s : ℝ) (hR : 0 < R)
    (hOA : B.sqDist O (p, q) = R ^ 2) (hOB : B.sqDist O (-m, 0) = R ^ 2)
    (hOC : B.sqDist O (n, 0) = R ^ 2)
    (hr : 0 < r) (hE : B.TouchesSegAt P r (0, 0) (n, 0) E)
    (hF : B.TouchesSegAt P r (0, 0) (p, q) F) (hT1 : B.TouchesCircle O R P r)
    (hs : 0 < s) (hG : B.TouchesSegAt Q s (0, 0) (-m, 0) G)
    (hH : B.TouchesSegAt Q s (0, 0) (p, q) H) (hT2 : B.TouchesCircle O R Q s) :
    B.cross P (B.incenter (p, q) (-m, 0) (n, 0)) Q = 0 := by
  obtain ⟨d, hd⟩ : ∃ d, d = √(p ^ 2 + q ^ 2) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = √((p - n) ^ 2 + q ^ 2) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = √((p + m) ^ 2 + q ^ 2) := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; positivity
  have hb0 : 0 < b := by rw [hb]; positivity
  have hg0 : 0 < g := by rw [hg]; positivity
  have hd2 : d ^ 2 = p ^ 2 + q ^ 2 := by rw [hd]; exact Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = (p - n) ^ 2 + q ^ 2 := by rw [hb]; exact Real.sq_sqrt (by positivity)
  have hg2 : g ^ 2 = (p + m) ^ 2 + q ^ 2 := by rw [hg]; exact Real.sq_sqrt (by positivity)
  have hP := half m n p q d b g hm hn hq hd0 hd2 hb0 hb2 hg0 hg2 O P E F R r hR hr hOA hOB hOC
    hE hF hT1
  -- the other side, by reflection
  have hQ := half n m (-p) q d g b hn hm hq hd0 (by rw [hd2]; ring) hg0
    (by rw [hg2]; ring) hb0 (by rw [hb2]; ring) (refl O) (refl Q) (refl G) (refl H) R s hR hs
    (by simpa [refl] using (sqDist_refl O (p, q)).trans hOA)
    (by simpa [refl] using (sqDist_refl O (n, 0)).trans hOC)
    (by simpa [refl] using (sqDist_refl O (-m, 0)).trans hOB)
    (by simpa [refl] using touch_refl hG) (by simpa [refl] using touch_refl hH)
    (touchCircle_refl hT2)
  rw [incenter_normal m n p q b g hm hn hb hg]
  obtain ⟨P1, P2⟩ := P
  obtain ⟨Q1, Q2⟩ := Q
  simp only [refl, Prod.mk.injEq] at hP hQ
  obtain ⟨rfl, rfl⟩ := hP
  have hQ1 : Q1 = -(((n + m) * d - g * n + b * m) / (n + m + g + b)) := by
    have := hQ.1; linarith
  have hQ2 := hQ.2
  rw [hQ1, hQ2]
  have hS : 0 < m + n + b + g := by positivity
  have hS' : n + m + g + b = m + n + b + g := by ring
  rw [hS']
  have key := J2 m n p q d hd2 b g
  unfold B.cross
  refine (mul_eq_zero.1 (?_ : _ * ((m + n + b + g) ^ 2 * q) = 0)).resolve_right (by positivity)
  field_simp
  linear_combination key

/-- An orthogonal change of frame (rotation, then optionally a reflection), centred at `D`. -/
def psi (D : ℝ × ℝ) (c s ε : ℝ) (X : ℝ × ℝ) : ℝ × ℝ :=
  (c * (X.1 - D.1) + s * (X.2 - D.2), ε * (-s * (X.1 - D.1) + c * (X.2 - D.2)))

section psi
variable {D : ℝ × ℝ} {c s ε : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hε : ε ^ 2 = 1)
include hcs hε

lemma sqDist_psi (X Y : ℝ × ℝ) : B.sqDist (psi D c s ε X) (psi D c s ε Y) = B.sqDist X Y := by
  simp only [B.sqDist, psi]
  linear_combination ((X.1 - Y.1) ^ 2 + (X.2 - Y.2) ^ 2) * hcs +
    (-s * (X.1 - Y.1) + c * (X.2 - Y.2)) ^ 2 * hε

lemma cross_psi (X Y Z : ℝ × ℝ) :
    B.cross (psi D c s ε X) (psi D c s ε Y) (psi D c s ε Z) = ε * B.cross X Y Z := by
  simp only [B.cross, psi]
  linear_combination (ε * ((Y.1 - X.1) * (Z.2 - X.2) - (Y.2 - X.2) * (Z.1 - X.1))) * hcs

lemma touch_psi {P : ℝ × ℝ} {r : ℝ} {D' X T : ℝ × ℝ} (h : B.TouchesSegAt P r D' X T) :
    B.TouchesSegAt (psi D c s ε P) r (psi D c s ε D') (psi D c s ε X) (psi D c s ε T) := by
  obtain ⟨⟨t, ht0, ht1, hT⟩, h2, h3⟩ := h
  refine ⟨⟨t, ht0, ht1, ?_⟩, ?_, ?_⟩
  · simp only [psi, hT]; ext <;> simp <;> ring
  · rw [sqDist_psi hcs hε]; exact h2
  · simp only [psi]
    linear_combination ((P.1 - T.1) * (X.1 - D'.1) + (P.2 - T.2) * (X.2 - D'.2)) * hcs +
      (-s * (P.1 - T.1) + c * (P.2 - T.2)) * (-s * (X.1 - D'.1) + c * (X.2 - D'.2)) * hε
      + h3

lemma touchCircle_psi {O P : ℝ × ℝ} {R r : ℝ} (h : B.TouchesCircle O R P r) :
    B.TouchesCircle (psi D c s ε O) R (psi D c s ε P) r := by
  unfold B.TouchesCircle at *
  simpa only [sqDist_psi hcs hε] using h

lemma incenter_psi (X Y Z : ℝ × ℝ) (hS : 0 < B.edist' Y Z + B.edist' Z X + B.edist' X Y) :
    B.incenter (psi D c s ε X) (psi D c s ε Y) (psi D c s ε Z) =
      psi D c s ε (B.incenter X Y Z) := by
  have h1 : B.edist' (psi D c s ε Y) (psi D c s ε Z) = B.edist' Y Z := by
    unfold B.edist'; rw [sqDist_psi hcs hε]
  have h2 : B.edist' (psi D c s ε Z) (psi D c s ε X) = B.edist' Z X := by
    unfold B.edist'; rw [sqDist_psi hcs hε]
  have h3 : B.edist' (psi D c s ε X) (psi D c s ε Y) = B.edist' X Y := by
    unfold B.edist'; rw [sqDist_psi hcs hε]
  simp only [B.incenter, h1, h2, h3]
  generalize B.edist' Y Z = a at *
  generalize B.edist' Z X = b at *
  generalize B.edist' X Y = g at *
  simp only [psi]
  have hS' : a + b + g ≠ 0 := hS.ne'
  ext <;> simp only <;> field_simp <;> ring

end psi

theorem statementB : B.Statement := by
  intro X Y Z D O P Q E F G H R r s hc hD hR hOA hOB hOC hr hE hF hT1 hs hG hH hT2
  have hYZ := Equiv.ne_of_cross hc
  obtain ⟨t, ht0, ht1, hDt⟩ := hD
  obtain ⟨a, ha⟩ : ∃ a, a = B.edist' Y Z := ⟨_, rfl⟩
  have ha2 : a ^ 2 = (Z.1 - Y.1) ^ 2 + (Z.2 - Y.2) ^ 2 := by
    rw [ha]; unfold B.edist' B.sqDist
    rw [Real.sq_sqrt (by positivity)]; ring
  have ha0 : 0 < a := by
    rw [ha]; unfold B.edist' B.sqDist
    apply Real.sqrt_pos.2
    by_contra hneg
    apply hYZ
    have h1 : (Y.1 - Z.1) ^ 2 + (Y.2 - Z.2) ^ 2 = 0 := by
      have := sq_nonneg (Y.1 - Z.1); have := sq_nonneg (Y.2 - Z.2); push Not at hneg; linarith
    have h2 : Y.1 - Z.1 = 0 := by nlinarith [sq_nonneg (Y.1 - Z.1), sq_nonneg (Y.2 - Z.2)]
    have h3 : Y.2 - Z.2 = 0 := by nlinarith [sq_nonneg (Y.1 - Z.1), sq_nonneg (Y.2 - Z.2)]
    exact Prod.ext (by linarith) (by linarith)
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = (Z.1 - Y.1) / a := ⟨_, rfl⟩
  obtain ⟨s0, hs0⟩ : ∃ s0, s0 = (Z.2 - Y.2) / a := ⟨_, rfl⟩
  have hZ1 : Z.1 - Y.1 = a * c0 := by rw [hc0]; field_simp
  have hZ2 : Z.2 - Y.2 = a * s0 := by rw [hs0]; field_simp
  have hcs : c0 ^ 2 + s0 ^ 2 = 1 := by
    have : a ^ 2 * (c0 ^ 2 + s0 ^ 2) = a ^ 2 * 1 := by
      have h := ha2; rw [hZ1, hZ2] at h; linear_combination -h
    exact mul_left_cancel₀ (by positivity) this
  -- height of A above the line BC
  obtain ⟨yA, hyA⟩ : ∃ yA, yA = -s0 * (X.1 - D.1) + c0 * (X.2 - D.2) := ⟨_, rfl⟩
  have hyAc : yA * a = B.cross X Y Z := by
    rw [hyA, hDt]; unfold B.cross
    simp only
    have e1 : Z.1 = Y.1 + a * c0 := by linarith
    have e2 : Z.2 = Y.2 + a * s0 := by linarith
    rw [e1, e2]
    ring
  have hyA0 : yA ≠ 0 := by
    intro h; rw [h, zero_mul] at hyAc; exact hc hyAc.symm
  obtain ⟨ε, hε, hεy⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ 0 < ε * yA := by
    rcases lt_or_gt_of_ne hyA0 with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  have hε0 : ε ≠ 0 := by rintro rfl; norm_num at hε
  -- the frame change
  have hψD : psi D c0 s0 ε D = (0, 0) := by simp [psi]
  have hψY : psi D c0 s0 ε Y = (-(t * a), 0) := by
    have u1 : Y.1 - D.1 = -(t * (a * c0)) := by rw [hDt]; simp only; rw [← hZ1]; ring
    have u2 : Y.2 - D.2 = -(t * (a * s0)) := by rw [hDt]; simp only; rw [← hZ2]; ring
    simp only [psi, u1, u2]
    ext
    · simp only; linear_combination (-(t * a)) * hcs
    · simp only; ring
  have hψZ : psi D c0 s0 ε Z = ((1 - t) * a, 0) := by
    have u1 : Z.1 - D.1 = (1 - t) * (a * c0) := by rw [hDt]; simp only; rw [← hZ1]; ring
    have u2 : Z.2 - D.2 = (1 - t) * (a * s0) := by rw [hDt]; simp only; rw [← hZ2]; ring
    simp only [psi, u1, u2]
    ext
    · simp only; linear_combination ((1 - t) * a) * hcs
    · simp only; ring
  have hψX2 : (psi D c0 s0 ε X).2 = ε * yA := by simp [psi, hyA]
  have hq : 0 < (psi D c0 s0 ε X).2 := by rw [hψX2]; exact hεy
  have hm : 0 < t * a := by positivity
  have hn : 0 < (1 - t) * a := mul_pos (by linarith) ha0
  have hS : 0 < B.edist' Y Z + B.edist' Z X + B.edist' X Y := by
    have h1 : 0 < B.edist' Y Z := by rw [← ha]; exact ha0
    have h2 : 0 ≤ B.edist' Z X := Real.sqrt_nonneg _
    have h3 : 0 ≤ B.edist' X Y := Real.sqrt_nonneg _
    linarith
  have key := core (t * a) ((1 - t) * a) (psi D c0 s0 ε X).1 (psi D c0 s0 ε X).2 hm hn hq
    (psi D c0 s0 ε O) (psi D c0 s0 ε P) (psi D c0 s0 ε Q) (psi D c0 s0 ε E) (psi D c0 s0 ε F)
    (psi D c0 s0 ε G) (psi D c0 s0 ε H) R r s hR
    (by have := sqDist_psi (D := D) hcs hε O X; rw [hOA] at this; exact this)
    (by have := sqDist_psi (D := D) hcs hε O Y; rw [hψY, hOB] at this; exact this)
    (by have := sqDist_psi (D := D) hcs hε O Z; rw [hψZ, hOC] at this; exact this)
    hr (by have := touch_psi (D := D) hcs hε hE; rw [hψD, hψZ] at this; exact this)
    (by have := touch_psi (D := D) hcs hε hF; rw [hψD] at this; exact this)
    (touchCircle_psi (D := D) hcs hε hT1) hs
    (by have := touch_psi (D := D) hcs hε hG; rw [hψD, hψY] at this; exact this)
    (by have := touch_psi (D := D) hcs hε hH; rw [hψD] at this; exact this)
    (touchCircle_psi (D := D) hcs hε hT2)
  have hI := incenter_psi (D := D) hcs hε X Y Z hS
  rw [hψY, hψZ] at hI
  have key' : B.cross (psi D c0 s0 ε P) (psi D c0 s0 ε (B.incenter X Y Z)) (psi D c0 s0 ε Q) = 0 := by
    rw [← hI]; exact key
  rw [cross_psi (D := D) hcs hε] at key'
  exact (mul_eq_zero.1 key').resolve_left hε0

end TuriMath.Thebault.Proof

/-- **Thébault's theorem (Sawayama–Thébault)**, statement A. -/
theorem TuriMath.Thebault.main : TuriMath.Thebault.A.Statement :=
  TuriMath.Thebault.equiv.2 TuriMath.Thebault.Proof.statementB
