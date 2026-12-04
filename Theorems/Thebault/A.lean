import Mathlib

/-!
# Thébault's theorem (Sawayama–Thébault), statement A

Formalizer A (Noether). Source: J.-L. Ayme, "Sawayama and Thébault's theorem",
Forum Geometricorum 3 (2003) 225–229, §3, Theorem 2.
-/

namespace TuriMath.Thebault.A

open EuclideanGeometry

/-- The Euclidean plane. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- "`ω` touches `Γ`": the two circles are tangent, internally (either way round) or externally.
The source says only "touches", so every kind of tangency is allowed. -/
def Touches (ω Γ : Sphere Pt) : Prop :=
  ω.IsIntTangent Γ ∨ Γ.IsIntTangent ω ∨ ω.IsExtTangent Γ

/-- **Thébault's theorem (Sawayama–Thébault).**

Source line → Lean:
* "a triangle ABC" → points `A B C` in the Euclidean plane `Pt`, affinely independent
  (`hABC`), so the triangle is non-degenerate; `T` is that triangle.
* "a straight line AD … cutting the side BC at D" → `Sbtw ℝ B D C`: D lies on side BC,
  strictly between B and C. The line AD is `line[ℝ, D, A]`.
* "I is the center of the incircle of triangle ABC" → `T.incenter` (Mathlib's incenter).
* "the circumcircle of ABC" → `T.circumsphere` (Mathlib's circumsphere).
* "P … the center of the circle which touches DC, DA at E, F" → a circle `ω₁` of positive
  radius (`0 < ω₁.radius`: it is a circle, not a point) tangent to the line DC at `E` and to
  the line DA at `F`, with `E` on segment DC (`Wbtw ℝ D E C`) and `F` on segment DA
  (`Wbtw ℝ D F A`). P is `ω₁.center`.
* "and the circumcircle of ABC" → `Touches ω₁ T.circumsphere`.
* "Q … the center of a further circle which touches DB, DA in G, H and the circumcircle" →
  the same for `ω₂` with `G` on segment DB and `H` on segment DA. Q is `ω₂.center`.
* "Then P, I and Q are collinear" → `Collinear ℝ {ω₁.center, T.incenter, ω₂.center}`.

E, F, G, H only name the points of contact; the conclusion is about P, I, Q only.

Choices:
* The plane is `EuclideanSpace ℝ (Fin 2)`, because the source is plane geometry.
* "touches DC" means tangent to the line DC at a point of the segment DC. Mathlib's
  `Sphere.IsTangentAt` is for lines, and `Wbtw` keeps the contact point on the segment.
* "touches … the circumcircle" is any tangency (`Touches`), not only internal tangency:
  the source does not say which. Because E lies inside the circumcircle, only internal
  tangency can occur, so this does not change the theorem.
* There is no uniqueness claim, and no hypothesis that P ≠ Q or that the circles are distinct. -/
def Statement : Prop :=
  ∀ (A B C D E F G H : Pt) (hABC : AffineIndependent ℝ ![A, B, C]) (ω₁ ω₂ : Sphere Pt),
    let T : Affine.Triangle ℝ Pt := ⟨![A, B, C], hABC⟩
    Sbtw ℝ B D C →
    0 < ω₁.radius →
    Wbtw ℝ D E C → ω₁.IsTangentAt E line[ℝ, D, C] →
    Wbtw ℝ D F A → ω₁.IsTangentAt F line[ℝ, D, A] →
    Touches ω₁ T.circumsphere →
    0 < ω₂.radius →
    Wbtw ℝ D G B → ω₂.IsTangentAt G line[ℝ, D, B] →
    Wbtw ℝ D H A → ω₂.IsTangentAt H line[ℝ, D, A] →
    Touches ω₂ T.circumsphere →
    Collinear ℝ {ω₁.center, T.incenter, ω₂.center}

/-! ## Sanity section

All hypotheses of `Statement` hold at once. The configuration (all coordinates rational):
`A = (0, 32)`, `B = (-24, 0)`, `C = (24, 0)`, `D = (0, 0)`; circumcircle centre `(0, 7)`,
radius `25`; `ω₁` has centre `(12, 12)`, radius `12`, touching `DC` at `E = (12, 0)` and `DA`
at `F = (0, 12)`; `ω₂` has centre `(-12, 12)`, radius `12`, touching `DB` at `G = (-12, 0)` and
`DA` at `H = (0, 12)`. Both circles touch the circumcircle internally: the centre distance is
`√(12² + 5²) = 13 = 25 - 12`. -/

lemma dist_pt (a b c d : ℝ) :
    dist (!₂[a, b] : Pt) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma vsub_pt (a b c d : ℝ) : (!₂[a, b] : Pt) -ᵥ !₂[c, d] = !₂[a - c, b - d] := by
  rw [vsub_eq_sub]; ext i; fin_cases i <;> simp

lemma inner_pt (a b c d : ℝ) : inner ℝ (!₂[a, b] : Pt) !₂[c, d] = a * c + b * d := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]; ring

lemma sqrt_sq_eq {x r : ℝ} (hr : 0 ≤ r) (h : x = r ^ 2) : √x = r := by
  rw [h, Real.sqrt_sq hr]

lemma sanity_affineIndependent :
    AffineIndependent ℝ ![(!₂[0, 32] : Pt), !₂[-24, 0], !₂[24, 0]] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hs
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hs
  simp only [Fin.sum_univ_three] at hw hs
  have h0 := congrArg (fun v : Pt => v 0) hs
  have h1 := congrArg (fun v : Pt => v 1) hs
  simp at h0 h1
  intro i; fin_cases i <;> simp <;> linarith

lemma sanity_circumsphere :
    (⟨![!₂[0, 32], !₂[-24, 0], !₂[24, 0]], sanity_affineIndependent⟩ :
      Affine.Triangle ℝ Pt).circumsphere = ⟨!₂[0, 7], 25⟩ := by
  set T : Affine.Triangle ℝ Pt := ⟨![!₂[0, 32], !₂[-24, 0], !₂[24, 0]], sanity_affineIndependent⟩
  symm
  refine T.circumsphere_unique_dist_eq.2 _ ⟨?_, ?_⟩
  · have : affineSpan ℝ (Set.range T.points) = ⊤ := by
      rw [T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one]
      simp
    rw [this]; exact AffineSubspace.mem_top _ _ _
  · rw [Set.range_subset_iff]
    intro i
    fin_cases i <;> simp [T]
    all_goals rw [← dist_eq_norm, dist_pt]; exact sqrt_sq_eq (by norm_num) (by norm_num)

lemma tangentAt_of (s : Sphere Pt) (X D Y : Pt) (hX : X ∈ s) (hXl : X ∈ line[ℝ, D, Y])
    (hD : inner ℝ (D -ᵥ X) (X -ᵥ s.center) = 0) (hY : inner ℝ (Y -ᵥ X) (X -ᵥ s.center) = 0) :
    s.IsTangentAt X line[ℝ, D, Y] := by
  refine ⟨hX, hXl, ?_⟩
  rw [affineSpan_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨Sphere.mem_orthRadius_iff_inner_left.2 hD, Sphere.mem_orthRadius_iff_inner_left.2 hY⟩

/-- Sanity: all hypotheses of `Statement` hold at once (configuration above). -/
example : ∃ (A B C D E F G H : Pt) (hABC : AffineIndependent ℝ ![A, B, C]) (ω₁ ω₂ : Sphere Pt),
    let T : Affine.Triangle ℝ Pt := ⟨![A, B, C], hABC⟩
    Sbtw ℝ B D C ∧
    0 < ω₁.radius ∧
    Wbtw ℝ D E C ∧ ω₁.IsTangentAt E line[ℝ, D, C] ∧
    Wbtw ℝ D F A ∧ ω₁.IsTangentAt F line[ℝ, D, A] ∧
    Touches ω₁ T.circumsphere ∧
    0 < ω₂.radius ∧
    Wbtw ℝ D G B ∧ ω₂.IsTangentAt G line[ℝ, D, B] ∧
    Wbtw ℝ D H A ∧ ω₂.IsTangentAt H line[ℝ, D, A] ∧
    Touches ω₂ T.circumsphere := by
  have hDE : Wbtw ℝ (!₂[0, 0] : Pt) !₂[12, 0] !₂[24, 0] :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by
      ext i; fin_cases i <;> norm_num [AffineMap.lineMap_apply]⟩
  have hDF : Wbtw ℝ (!₂[0, 0] : Pt) !₂[0, 12] !₂[0, 32] :=
    ⟨3 / 8, ⟨by norm_num, by norm_num⟩, by
      ext i; fin_cases i <;> norm_num [AffineMap.lineMap_apply]⟩
  have hDG : Wbtw ℝ (!₂[0, 0] : Pt) !₂[-12, 0] !₂[-24, 0] :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by
      ext i; fin_cases i <;> norm_num [AffineMap.lineMap_apply]⟩
  have hBDC : Sbtw ℝ (!₂[-24, 0] : Pt) !₂[0, 0] !₂[24, 0] := by
    refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, by
      ext i; fin_cases i <;> norm_num [AffineMap.lineMap_apply]⟩, ?_, ?_⟩
    · intro h; have := congrArg (fun v : Pt => v 0) h; norm_num at this
    · intro h; have := congrArg (fun v : Pt => v 0) h; norm_num at this
  have hTouch : ∀ c : ℝ, (c = 12 ∨ c = -12) →
      Touches ⟨!₂[c, 12], 12⟩ ⟨!₂[0, 7], 25⟩ := by
    intro c hc
    left
    rw [Sphere.isIntTangent_iff_dist_center]
    refine ⟨?_, by norm_num, by norm_num⟩
    simp only [dist_pt]
    rcases hc with rfl | rfl <;> exact sqrt_sq_eq (by norm_num) (by norm_num)
  refine ⟨!₂[0, 32], !₂[-24, 0], !₂[24, 0], !₂[0, 0], !₂[12, 0], !₂[0, 12], !₂[-12, 0],
    !₂[0, 12], sanity_affineIndependent, ⟨!₂[12, 12], 12⟩, ⟨!₂[-12, 12], 12⟩, ?_⟩
  simp only [sanity_circumsphere]
  refine ⟨hBDC, by norm_num, hDE, ?_, hDF, ?_, hTouch 12 (by norm_num), by norm_num, hDG, ?_,
    hDF, ?_, hTouch (-12) (by norm_num)⟩
  · exact tangentAt_of _ _ _ _
      (by simp [mem_sphere, dist_pt])
      hDE.mem_affineSpan (by rw [vsub_pt, vsub_pt, inner_pt]; norm_num)
      (by rw [vsub_pt, vsub_pt, inner_pt]; norm_num)
  · exact tangentAt_of _ _ _ _
      (by simp [mem_sphere, dist_pt])
      hDF.mem_affineSpan (by rw [vsub_pt, vsub_pt, inner_pt]; norm_num)
      (by rw [vsub_pt, vsub_pt, inner_pt]; norm_num)
  · exact tangentAt_of _ _ _ _
      (by simp [mem_sphere, dist_pt])
      hDG.mem_affineSpan (by rw [vsub_pt, vsub_pt, inner_pt]; norm_num)
      (by rw [vsub_pt, vsub_pt, inner_pt]; norm_num)
  · exact tangentAt_of _ _ _ _
      (by simp [mem_sphere, dist_pt])
      hDF.mem_affineSpan (by rw [vsub_pt, vsub_pt, inner_pt]; norm_num)
      (by rw [vsub_pt, vsub_pt, inner_pt]; norm_num)

end TuriMath.Thebault.A
