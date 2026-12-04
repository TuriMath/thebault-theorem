import Mathlib

/-!
# Thébault's theorem (Sawayama–Thébault), statement B

Formalizer B (Gauss). An elementary, coordinate statement: points of the Euclidean plane
are pairs of reals `(x, y)`, and every geometric notion is written out by hand with
squared distances, dot products and the 2D cross product. No Mathlib geometry
(`Sphere`, `incenter`, `Collinear`, `Wbtw`) is used, on purpose, so that the A ↔ B check
compares two genuinely different phrasings.

(`ℝ × ℝ` carries the sup metric in Mathlib; this file never uses `dist` on it. All
distances are Euclidean, through `sqDist` / `edist'` below.)

## Source (Ayme, Forum Geometricorum 3 (2003), §3, Theorem 2) → Lean, one line each

* "a triangle ABC" → `cross A B C ≠ 0` (A, B, C not collinear: a non-degenerate triangle).
* "a straight line AD is drawn, cutting the side BC at D" → `OnOpenSeg B D C`
  (D strictly between B and C).
* "I is the center of the incircle of triangle ABC" → `incenter A B C`, the point
  `(a·A + b·B + c·C) / (a + b + c)` with `a = |BC|, b = |CA|, c = |AB|`.
* "the circumcircle of ABC" → centre `O`, radius `R > 0`, with `|OA| = |OB| = |OC| = R`.
* "the circle [centre P] which touches DC, DA at E, F" → radius `r > 0`,
  `TouchesSegAt P r D C E` and `TouchesSegAt P r D A F`: E lies on segment DC,
  `|PE| = r` and `PE ⟂ DC` (so line DC is tangent to the circle at E); same for F on DA.
* "[and touches] the circumcircle of ABC" → `TouchesCircle O R P r`:
  `|OP| = R + r` (external) or `|OP| = |R − r|` (internal). The theorem does not say
  which; in the actual figure it is internal, and the other case cannot occur, so
  allowing both only makes the statement stronger.
* "Q the center of a further circle which touches DB, DA in G, H and the circumcircle"
  → radius `s > 0`, `TouchesSegAt Q s D B G`, `TouchesSegAt Q s D A H`,
  `TouchesCircle O R Q s`.
* "Then P, I and Q are collinear" → `cross P (incenter A B C) Q = 0`.

The contact points are on the closed segments; the endpoints are impossible anyway
(at E = D the circle would have radius 0; at E = C the line BC would be tangent to the
circumcircle), so open or closed segments give the same theorem.
-/

namespace TuriMath.Thebault.B

/-- Squared Euclidean distance between two points of the plane. -/
def sqDist (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Euclidean distance between two points of the plane. -/
noncomputable def edist' (p q : ℝ × ℝ) : ℝ := Real.sqrt (sqDist p q)

/-- The 2D cross product of `B - A` and `C - A`. It is `0` iff A, B, C are collinear. -/
def cross (A B C : ℝ × ℝ) : ℝ := (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)

/-- `X` lies on the closed segment from `U` to `V`. -/
def OnSeg (U X V : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ X = (U.1 + t * (V.1 - U.1), U.2 + t * (V.2 - U.2))

/-- `X` lies strictly between `U` and `V`. -/
def OnOpenSeg (U X V : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ X = (U.1 + t * (V.1 - U.1), U.2 + t * (V.2 - U.2))

/-- The incenter of triangle ABC: `(a·A + b·B + c·C)/(a + b + c)`, where `a = |BC|`,
`b = |CA|`, `c = |AB|`. -/
noncomputable def incenter (A B C : ℝ × ℝ) : ℝ × ℝ :=
  let a := edist' B C
  let b := edist' C A
  let c := edist' A B
  ((a * A.1 + b * B.1 + c * C.1) / (a + b + c), (a * A.2 + b * B.2 + c * C.2) / (a + b + c))

/-- The circle with centre `P` and radius `r` touches the segment from `D` to `X` at the
point `T`: `T` is on the segment, `|PT| = r`, and `PT` is perpendicular to `DX`. -/
def TouchesSegAt (P : ℝ × ℝ) (r : ℝ) (D X T : ℝ × ℝ) : Prop :=
  OnSeg D T X ∧ sqDist P T = r ^ 2 ∧ (P.1 - T.1) * (X.1 - D.1) + (P.2 - T.2) * (X.2 - D.2) = 0

/-- The circle (centre `O`, radius `R`) and the circle (centre `P`, radius `r`) touch:
`|OP| = R + r` or `|OP| = |R - r|`. -/
def TouchesCircle (O : ℝ × ℝ) (R : ℝ) (P : ℝ × ℝ) (r : ℝ) : Prop :=
  sqDist O P = (R + r) ^ 2 ∨ sqDist O P = (R - r) ^ 2

/-- **Thébault's theorem (Sawayama–Thébault).** -/
def Statement : Prop :=
  ∀ (A B C D O P Q E F G H : ℝ × ℝ) (R r s : ℝ),
    -- triangle ABC, line AD cutting side BC at D
    cross A B C ≠ 0 → OnOpenSeg B D C →
    -- circumcircle of ABC: centre O, radius R
    0 < R → sqDist O A = R ^ 2 → sqDist O B = R ^ 2 → sqDist O C = R ^ 2 →
    -- circle (P, r) touching DC at E, DA at F, and the circumcircle
    0 < r → TouchesSegAt P r D C E → TouchesSegAt P r D A F → TouchesCircle O R P r →
    -- circle (Q, s) touching DB at G, DA at H, and the circumcircle
    0 < s → TouchesSegAt Q s D B G → TouchesSegAt Q s D A H → TouchesCircle O R Q s →
    -- P, I, Q collinear
    cross P (incenter A B C) Q = 0

/-! ## Sanity section

All hypotheses hold at once. Concrete case 1: the 13-14-15 triangle
`A = (0,12), B = (-5,0), C = (9,0)`, with D = (0,0) the foot of the altitude from A.
Circumcentre `O = (2, 33/8)`, `R = 65/8`. The circle in angle ADC has centre `P = (5,5)`,
radius 5, touching at `E = (5,0)`, `F = (0,5)`; `|OP| = 25/8 = R - 5`. The circle in angle
ADB has centre `Q = (-3,3)`, radius 3, touching at `G = (-3,0)`, `H = (0,3)`;
`|OQ| = 41/8 = R - 3`. Sides `a = 14, b = 15, c = 13`, so `I = (1,4)`, and
P − I = (4,1) = I − Q: P, I, Q are collinear. -/

section Sanity

lemma sqrt_eq_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x = y ^ 2) : Real.sqrt x = y := by
  rw [h]; exact Real.sqrt_sq hy

lemma incenter_13_14_15 : incenter (0, 12) (-5, 0) (9, 0) = (1, 4) := by
  have ha : edist' ((-5 : ℝ), (0 : ℝ)) (9, 0) = 14 := by
    unfold edist' sqDist; apply sqrt_eq_of_sq <;> norm_num
  have hb : edist' ((9 : ℝ), (0 : ℝ)) (0, 12) = 15 := by
    unfold edist' sqDist; apply sqrt_eq_of_sq <;> norm_num
  have hc : edist' ((0 : ℝ), (12 : ℝ)) (-5, 0) = 13 := by
    unfold edist' sqDist; apply sqrt_eq_of_sq <;> norm_num
  simp only [incenter, ha, hb, hc]
  norm_num

/-- Case 1: every hypothesis of `Statement` holds at once (so it is not vacuous). -/
example :
    let A : ℝ × ℝ := (0, 12); let B : ℝ × ℝ := (-5, 0); let C : ℝ × ℝ := (9, 0)
    let D : ℝ × ℝ := (0, 0); let O : ℝ × ℝ := (2, 33 / 8); let R : ℝ := 65 / 8
    let P : ℝ × ℝ := (5, 5); let r : ℝ := 5; let E : ℝ × ℝ := (5, 0); let F : ℝ × ℝ := (0, 5)
    let Q : ℝ × ℝ := (-3, 3); let s : ℝ := 3; let G : ℝ × ℝ := (-3, 0); let H : ℝ × ℝ := (0, 3)
    cross A B C ≠ 0 ∧ OnOpenSeg B D C ∧
    0 < R ∧ sqDist O A = R ^ 2 ∧ sqDist O B = R ^ 2 ∧ sqDist O C = R ^ 2 ∧
    0 < r ∧ TouchesSegAt P r D C E ∧ TouchesSegAt P r D A F ∧ TouchesCircle O R P r ∧
    0 < s ∧ TouchesSegAt Q s D B G ∧ TouchesSegAt Q s D A H ∧ TouchesCircle O R Q s := by
  intro A B C D O R P r E F Q s G H
  refine ⟨?_, ⟨5 / 14, ?_⟩, ?_, ?_, ?_, ?_, ?_, ⟨⟨5 / 9, ?_⟩, ?_, ?_⟩, ⟨⟨5 / 12, ?_⟩, ?_, ?_⟩,
    Or.inr ?_, ?_, ⟨⟨3 / 5, ?_⟩, ?_, ?_⟩, ⟨⟨1 / 4, ?_⟩, ?_, ?_⟩, Or.inr ?_⟩ <;>
    simp [A, B, C, D, O, R, P, r, E, F, Q, s, G, H, cross, sqDist, Prod.ext_iff] <;> norm_num

/-- Case 1: the conclusion holds (P = (5,5), I = (1,4), Q = (-3,3)). -/
example : cross (5, 5) (incenter (0, 12) (-5, 0) (9, 0)) (-3, 3) = 0 := by
  rw [incenter_13_14_15]; simp [cross]; norm_num

/-! Concrete case 2: the 15-20-25 right triangle `A = (0,12), B = (-9,0), C = (16,0)`,
D = (0,0). `O = (7/2, 0)` (midpoint of the hypotenuse BC), `R = 25/2`.
`P = (6,6)`, radius 6: `|OP|² = 25/4 + 36 = 169/4`, `|OP| = 13/2 = R - 6`.
`Q = (-4,4)`, radius 4: `|OQ|² = 225/4 + 16 = 289/4`, `|OQ| = 17/2 = R - 4`.
`a = 25, b = 20, c = 15`, so `I = (1,5)`, and P − I = (5,1) = I − Q. -/

lemma incenter_15_20_25 : incenter (0, 12) (-9, 0) (16, 0) = (1, 5) := by
  have ha : edist' ((-9 : ℝ), (0 : ℝ)) (16, 0) = 25 := by
    unfold edist' sqDist; apply sqrt_eq_of_sq <;> norm_num
  have hb : edist' ((16 : ℝ), (0 : ℝ)) (0, 12) = 20 := by
    unfold edist' sqDist; apply sqrt_eq_of_sq <;> norm_num
  have hc : edist' ((0 : ℝ), (12 : ℝ)) (-9, 0) = 15 := by
    unfold edist' sqDist; apply sqrt_eq_of_sq <;> norm_num
  simp only [incenter, ha, hb, hc]
  norm_num

/-- Case 2: every hypothesis holds at once. -/
example :
    let A : ℝ × ℝ := (0, 12); let B : ℝ × ℝ := (-9, 0); let C : ℝ × ℝ := (16, 0)
    let D : ℝ × ℝ := (0, 0); let O : ℝ × ℝ := (7 / 2, 0); let R : ℝ := 25 / 2
    let P : ℝ × ℝ := (6, 6); let r : ℝ := 6; let E : ℝ × ℝ := (6, 0); let F : ℝ × ℝ := (0, 6)
    let Q : ℝ × ℝ := (-4, 4); let s : ℝ := 4; let G : ℝ × ℝ := (-4, 0); let H : ℝ × ℝ := (0, 4)
    cross A B C ≠ 0 ∧ OnOpenSeg B D C ∧
    0 < R ∧ sqDist O A = R ^ 2 ∧ sqDist O B = R ^ 2 ∧ sqDist O C = R ^ 2 ∧
    0 < r ∧ TouchesSegAt P r D C E ∧ TouchesSegAt P r D A F ∧ TouchesCircle O R P r ∧
    0 < s ∧ TouchesSegAt Q s D B G ∧ TouchesSegAt Q s D A H ∧ TouchesCircle O R Q s := by
  intro A B C D O R P r E F Q s G H
  refine ⟨?_, ⟨9 / 25, ?_⟩, ?_, ?_, ?_, ?_, ?_, ⟨⟨3 / 8, ?_⟩, ?_, ?_⟩, ⟨⟨1 / 2, ?_⟩, ?_, ?_⟩,
    Or.inr ?_, ?_, ⟨⟨4 / 9, ?_⟩, ?_, ?_⟩, ⟨⟨1 / 3, ?_⟩, ?_, ?_⟩, Or.inr ?_⟩ <;>
    simp [A, B, C, D, O, R, P, r, E, F, Q, s, G, H, cross, sqDist, Prod.ext_iff] <;> norm_num

/-- Case 2: the conclusion holds (P = (6,6), I = (1,5), Q = (-4,4)). -/
example : cross (6, 6) (incenter (0, 12) (-9, 0) (16, 0)) (-4, 4) = 0 := by
  rw [incenter_15_20_25]; simp [cross]; norm_num

/-- The touching condition has teeth: in case 1, the circle centre (5,5) of radius 5 does
*not* touch DC at E = (4,0) (wrong point), nor does a circle of radius 4 centred (4,4)
touch the circumcircle. -/
example : ¬ TouchesSegAt (5, 5) 5 (0, 0) (9, 0) (4, 0) := by
  rintro ⟨-, h, -⟩; simp [sqDist] at h; norm_num at h

example : ¬ TouchesCircle (2, 33 / 8) (65 / 8) (4, 4) 4 := by
  rintro (h | h) <;> simp [sqDist] at h <;> norm_num at h

end Sanity

end TuriMath.Thebault.B
