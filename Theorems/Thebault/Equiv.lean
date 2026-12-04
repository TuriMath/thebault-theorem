import Theorems.Thebault.A
import Theorems.Thebault.B

open EuclideanGeometry

namespace TuriMath.Thebault.Equiv

abbrev Pt := A.Pt

/-- Coordinates to the Euclidean plane. -/
def e (p : ℝ × ℝ) : Pt := !₂[p.1, p.2]
/-- Euclidean plane to coordinates. -/
def r2 (x : Pt) : ℝ × ℝ := (x 0, x 1)

@[simp] lemma e0 (p : ℝ × ℝ) : e p 0 = p.1 := by simp [e]
@[simp] lemma e1 (p : ℝ × ℝ) : e p 1 = p.2 := by simp [e]

lemma e_r2 (x : Pt) : e (r2 x) = x := by
  ext i; fin_cases i <;> simp [e, r2]

lemma r2_e (p : ℝ × ℝ) : r2 (e p) = p := by simp [e, r2]

lemma dist_e (p q : ℝ × ℝ) : dist (e p) (e q) = B.edist' p q := by
  rw [EuclideanSpace.dist_eq]
  simp [e, B.edist', B.sqDist, Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma sqDist_eq (p q : ℝ × ℝ) : B.sqDist p q = dist (e p) (e q) ^ 2 := by
  rw [dist_e, B.edist', Real.sq_sqrt]; unfold B.sqDist; positivity

lemma weightsUnnorm_eq (T : Affine.Triangle ℝ Pt) (i : Fin 3) :
    T.excenterWeightsUnnorm ∅ i =
      dist (T.points (i + 1)) (T.points (i + 2)) / (2 * T.volume) := by
  have hv := T.volume_eq_height_mul (i₁ := i) (i₂ := i + 1) (i₃ := i + 2)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have hh := T.height_pos i
  have hd : 0 < dist (T.points (i + 1)) (T.points (i + 2)) := by
    apply dist_pos.2
    intro h
    have := T.independent.injective h
    fin_cases i <;> simp at this
  simp only [Affine.Simplex.excenterWeightsUnnorm, Finset.notMem_empty, ite_false, one_mul]
  rw [hv]
  field_simp

lemma incenter_eq (T : Affine.Triangle ℝ Pt) :
    T.incenter = ∑ i, (dist (T.points (i + 1)) (T.points (i + 2)) /
        (dist (T.points 1) (T.points 2) + dist (T.points 2) (T.points 0)
          + dist (T.points 0) (T.points 1))) • T.points i := by
  classical
  set S := dist (T.points 1) (T.points 2) + dist (T.points 2) (T.points 0)
          + dist (T.points 0) (T.points 1) with hS
  have hs : ∑ i, T.excenterWeightsUnnorm ∅ i = S / (2 * T.volume) := by
    simp only [weightsUnnorm_eq]
    rw [Fin.sum_univ_three, hS]
    simp only [← add_div]
    norm_num [Fin.isValue]
  rw [Affine.Simplex.incenter_eq_affineCombination,
    Finset.affineCombination_eq_linear_combination _ _ _ (by simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Affine.Simplex.excenterWeights, Pi.smul_apply, hs, weightsUnnorm_eq, smul_eq_mul]
  have hd : ∀ i j : Fin 3, i ≠ j → 0 < dist (T.points i) (T.points j) := fun i j h =>
    dist_pos.2 fun h' => h (T.independent.injective h')
  have hV : 0 < T.volume := by
    rw [T.volume_eq_height_mul (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)]
    have := T.height_pos 0
    have := hd 1 2 (by decide)
    positivity
  have hSpos : 0 < S := by
    have := hd 1 2 (by decide); have := hd 2 0 (by decide); have := hd 0 1 (by decide)
    rw [hS]; positivity
  field_simp

lemma collinear_iff_cross (X Y Z : ℝ × ℝ) :
    Collinear ℝ ({e X, e Y, e Z} : Set Pt) ↔ B.cross X Y Z = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  constructor
  · rintro ⟨p₀, v, h⟩
    obtain ⟨a, ha⟩ := h (e X) (by simp)
    obtain ⟨b, hb⟩ := h (e Y) (by simp)
    obtain ⟨c, hc⟩ := h (e Z) (by simp)
    have fa := fun i => congrFun (congrArg (fun x : Pt => (x : Fin 2 → ℝ)) ha) i
    have fb := fun i => congrFun (congrArg (fun x : Pt => (x : Fin 2 → ℝ)) hb) i
    have fc := fun i => congrFun (congrArg (fun x : Pt => (x : Fin 2 → ℝ)) hc) i
    simp [e] at fa fb fc
    obtain ⟨a0, a1⟩ := fa; obtain ⟨b0, b1⟩ := fb; obtain ⟨c0, c1⟩ := fc
    unfold B.cross
    rw [b0, b1, c0, c1, a0, a1]; ring
  · intro h
    unfold B.cross at h
    by_cases hXY : X = Y
    · subst hXY
      refine ⟨e X, e Z -ᵥ e X, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · have hv : (Y.1 - X.1 ≠ 0) ∨ (Y.2 - X.2 ≠ 0) := by
        by_contra hc
        push Not at hc
        exact hXY (Prod.ext (by linarith [hc.1]) (by linarith [hc.2]))
      refine ⟨e X, e Y -ᵥ e X, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · rcases hv with hv | hv
        · refine ⟨(Z.1 - X.1) / (Y.1 - X.1), ?_⟩
          ext i; fin_cases i
          · simp [e]; field_simp; ring
          · simp [e]; field_simp; linarith
        · refine ⟨(Z.2 - X.2) / (Y.2 - X.2), ?_⟩
          ext i; fin_cases i
          · simp [e]; field_simp; linarith
          · simp [e]; field_simp; ring

lemma indep_iff (X Y Z : ℝ × ℝ) :
    AffineIndependent ℝ ![e X, e Y, e Z] ↔ B.cross X Y Z ≠ 0 := by
  rw [affineIndependent_iff_not_collinear_set, collinear_iff_cross]

lemma onSeg_iff (U X V : ℝ × ℝ) : B.OnSeg U X V ↔ Wbtw ℝ (e U) (e X) (e V) := by
  constructor
  · rintro ⟨t, h0, h1, rfl⟩
    refine ⟨t, ⟨h0, h1⟩, ?_⟩
    ext i; fin_cases i <;> simp [e, AffineMap.lineMap_apply] <;> ring
  · rintro ⟨t, ⟨h0, h1⟩, h⟩
    refine ⟨t, h0, h1, ?_⟩
    have a := congrFun (congrArg (fun x : Pt => (x : Fin 2 → ℝ)) h)
    have a0 := a 0; have a1 := a 1
    simp [e, AffineMap.lineMap_apply] at a0 a1
    apply Prod.ext
    · simp only; rw [← a0]; ring
    · simp only; rw [← a1]; ring

lemma onOpenSeg_iff (U X V : ℝ × ℝ) (hUV : U ≠ V) :
    B.OnOpenSeg U X V ↔ Sbtw ℝ (e U) (e X) (e V) := by
  have hUV' : e U ≠ e V := fun h => hUV (by simpa [r2_e] using congrArg r2 h)
  rw [sbtw_iff_mem_image_Ioo_and_ne]
  simp only [hUV', ne_eq, not_false_eq_true, and_true, Set.mem_image]
  constructor
  · rintro ⟨t, h0, h1, rfl⟩
    refine ⟨t, ⟨h0, h1⟩, ?_⟩
    ext i; fin_cases i <;> simp [e, AffineMap.lineMap_apply] <;> ring
  · rintro ⟨t, ⟨h0, h1⟩, h⟩
    refine ⟨t, h0, h1, ?_⟩
    have a := congrFun (congrArg (fun x : Pt => (x : Fin 2 → ℝ)) h)
    have a0 := a 0; have a1 := a 1
    simp [e, AffineMap.lineMap_apply] at a0 a1
    apply Prod.ext
    · simp only; rw [← a0]; ring
    · simp only; rw [← a1]; ring

lemma inner_e (Y T P : ℝ × ℝ) :
    inner ℝ (e Y -ᵥ e T) (e T -ᵥ e P) = (Y.1 - T.1) * (T.1 - P.1) + (Y.2 - T.2) * (T.2 - P.2) := by
  simp only [e]; rw [A.vsub_pt, A.vsub_pt, A.inner_pt]

lemma mem_sphere_e (P T : ℝ × ℝ) (r : ℝ) (hr : 0 < r) :
    e T ∈ (⟨e P, r⟩ : Sphere Pt) ↔ B.sqDist P T = r ^ 2 := by
  rw [mem_sphere, sqDist_eq, dist_comm]
  constructor
  · intro h; simp [h]
  · intro h
    exact (sq_eq_sq₀ dist_nonneg hr.le).1 h

lemma tangent_iff (P : ℝ × ℝ) (r : ℝ) (hr : 0 < r) (D X T : ℝ × ℝ) :
    B.TouchesSegAt P r D X T ↔
      Wbtw ℝ (e D) (e T) (e X) ∧ (⟨e P, r⟩ : Sphere Pt).IsTangentAt (e T) line[ℝ, e D, e X] := by
  constructor
  · rintro ⟨hseg, hsq, hperp⟩
    have hW := (onSeg_iff _ _ _).1 hseg
    obtain ⟨t, -, -, hT⟩ := hseg
    refine ⟨hW, (mem_sphere_e P T r hr).2 hsq, hW.mem_affineSpan, ?_⟩
    rw [affineSpan_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨Sphere.mem_orthRadius_iff_inner_left.2 ?_, Sphere.mem_orthRadius_iff_inner_left.2 ?_⟩
    · show inner ℝ (e D -ᵥ e T) (e T -ᵥ e P) = 0
      rw [inner_e]
      subst hT
      simp only at hperp ⊢
      linear_combination t * hperp
    · show inner ℝ (e X -ᵥ e T) (e T -ᵥ e P) = 0
      rw [inner_e]
      subst hT
      simp only at hperp ⊢
      linear_combination (-(1 - t)) * hperp
  · rintro ⟨hW, hmem, -, hle⟩
    refine ⟨(onSeg_iff _ _ _).2 hW, (mem_sphere_e P T r hr).1 hmem, ?_⟩
    have hD := Sphere.mem_orthRadius_iff_inner_left.1 (hle (left_mem_affineSpan_pair ℝ (e D) (e X)))
    have hX := Sphere.mem_orthRadius_iff_inner_left.1 (hle (right_mem_affineSpan_pair ℝ (e D) (e X)))
    change inner ℝ (e D -ᵥ e T) (e T -ᵥ e P) = 0 at hD
    change inner ℝ (e X -ᵥ e T) (e T -ᵥ e P) = 0 at hX
    rw [inner_e] at hD hX
    linear_combination hD - hX

lemma touches_iff (O P : ℝ × ℝ) (R r : ℝ) (hR : 0 < R) (hr : 0 < r) :
    A.Touches (⟨e P, r⟩ : Sphere Pt) ⟨e O, R⟩ ↔ B.TouchesCircle O R P r := by
  unfold A.Touches B.TouchesCircle
  rw [Sphere.isIntTangent_iff_dist_center, Sphere.isIntTangent_iff_dist_center,
    Sphere.isExtTangent_iff_dist_center, sqDist_eq, dist_comm (e O)]
  simp only
  have hd := dist_nonneg (x := e P) (y := e O)
  set d := dist (e P) (e O)
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · right; rw [h]
    · right; rw [h]; ring
    · left; rw [h]; ring
  · rintro (h | h)
    · right; right
      refine ⟨?_, hr.le, hR.le⟩
      have := (sq_eq_sq₀ hd (by linarith : 0 ≤ R + r)).1 h
      linarith
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h' | h'
      · left; exact ⟨by linarith, hr.le, hR.le⟩
      · right; left; exact ⟨by linarith, hR.le, hr.le⟩

/-- The triangle with vertices `e A, e B, e C`. -/
def tri (X Y Z : ℝ × ℝ) (h : AffineIndependent ℝ ![e X, e Y, e Z]) : Affine.Triangle ℝ Pt :=
  ⟨![e X, e Y, e Z], h⟩

lemma incenter_tri (X Y Z : ℝ × ℝ) (h : AffineIndependent ℝ ![e X, e Y, e Z]) :
    (tri X Y Z h).incenter = e (B.incenter X Y Z) := by
  rw [incenter_eq]
  have h1 : dist (e Y) (e Z) = B.edist' Y Z := dist_e _ _
  have h2 : dist (e Z) (e X) = B.edist' Z X := dist_e _ _
  have h3 : dist (e X) (e Y) = B.edist' X Y := dist_e _ _
  ext i; fin_cases i <;>
  · simp [tri, Fin.sum_univ_three, B.incenter, h1, h2, h3, e0, e1]
    ring

lemma circumsphere_tri (X Y Z O : ℝ × ℝ) (R : ℝ) (h : AffineIndependent ℝ ![e X, e Y, e Z])
    (hR : 0 < R) (hX : B.sqDist O X = R ^ 2) (hY : B.sqDist O Y = R ^ 2)
    (hZ : B.sqDist O Z = R ^ 2) :
    (tri X Y Z h).circumsphere = ⟨e O, R⟩ := by
  set T := tri X Y Z h
  symm
  refine T.circumsphere_unique_dist_eq.2 _ ⟨?_, ?_⟩
  · have : affineSpan ℝ (Set.range T.points) = ⊤ := by
      rw [T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one]
      simp
    rw [this]; exact AffineSubspace.mem_top _ _ _
  · rw [Set.range_subset_iff]
    intro i
    have key : ∀ X : ℝ × ℝ, B.sqDist O X = R ^ 2 → e X ∈ (⟨e O, R⟩ : Sphere Pt) := by
      intro X hX
      rw [mem_sphere, dist_comm]
      exact (sq_eq_sq₀ dist_nonneg hR.le).1 (by rw [← sqDist_eq]; exact hX)
    fin_cases i
    · exact key X hX
    · exact key Y hY
    · exact key Z hZ

lemma ne_of_cross {X Y Z : ℝ × ℝ} (h : B.cross X Y Z ≠ 0) : Y ≠ Z := by
  rintro rfl; apply h; unfold B.cross; ring

end TuriMath.Thebault.Equiv

open TuriMath.Thebault.Equiv in
theorem TuriMath.Thebault.equiv : TuriMath.Thebault.A.Statement ↔ TuriMath.Thebault.B.Statement := by
  constructor
  · intro hA X Y Z D O P Q E F G H R r s hc hD hR hOX hOY hOZ hr hE hF hrt hs hG hH hst
    have hind := (indep_iff X Y Z).2 hc
    have hYZ := ne_of_cross hc
    have hD' := (onOpenSeg_iff Y D Z hYZ).1 hD
    have hcs : (⟨![e X, e Y, e Z], hind⟩ : Affine.Triangle ℝ Pt).circumsphere = ⟨e O, R⟩ :=
      circumsphere_tri X Y Z O R hind hR hOX hOY hOZ
    have hi : (⟨![e X, e Y, e Z], hind⟩ : Affine.Triangle ℝ Pt).incenter =
        e (B.incenter X Y Z) := incenter_tri X Y Z hind
    obtain ⟨hE1, hE2⟩ := (tangent_iff P r hr D Z E).1 hE
    obtain ⟨hF1, hF2⟩ := (tangent_iff P r hr D X F).1 hF
    obtain ⟨hG1, hG2⟩ := (tangent_iff Q s hs D Y G).1 hG
    obtain ⟨hH1, hH2⟩ := (tangent_iff Q s hs D X H).1 hH
    have key := hA (e X) (e Y) (e Z) (e D) (e E) (e F) (e G) (e H) hind ⟨e P, r⟩ ⟨e Q, s⟩
    dsimp only at key
    have hT1 : A.Touches (⟨e P, r⟩ : Sphere Pt)
        (⟨![e X, e Y, e Z], hind⟩ : Affine.Triangle ℝ Pt).circumsphere := by
      rw [hcs]; exact (touches_iff O P R r hR hr).2 hrt
    have hT2 : A.Touches (⟨e Q, s⟩ : Sphere Pt)
        (⟨![e X, e Y, e Z], hind⟩ : Affine.Triangle ℝ Pt).circumsphere := by
      rw [hcs]; exact (touches_iff O Q R s hR hs).2 hst
    have := key hD' hr hE1 hE2 hF1 hF2 hT1 hs hG1 hG2 hH1 hH2 hT2
    rw [hi] at this
    exact (collinear_iff_cross P _ Q).1 this
  · intro hB X₀ Y₀ Z₀ D₀ E₀ F₀ G₀ H₀ hind ω₁ ω₂ T hD hr₁ hE1 hE2 hF1 hF2 hT1 hr₂ hG1 hG2 hH1 hH2 hT2
    obtain ⟨X, rfl⟩ : ∃ X', X₀ = e X' := ⟨r2 _, (e_r2 _).symm⟩
    obtain ⟨Y, rfl⟩ : ∃ X', Y₀ = e X' := ⟨r2 _, (e_r2 _).symm⟩
    obtain ⟨Z, rfl⟩ : ∃ X', Z₀ = e X' := ⟨r2 _, (e_r2 _).symm⟩
    obtain ⟨D, rfl⟩ : ∃ X', D₀ = e X' := ⟨r2 _, (e_r2 _).symm⟩
    obtain ⟨E, rfl⟩ : ∃ X', E₀ = e X' := ⟨r2 _, (e_r2 _).symm⟩
    obtain ⟨F, rfl⟩ : ∃ X', F₀ = e X' := ⟨r2 _, (e_r2 _).symm⟩
    obtain ⟨G, rfl⟩ : ∃ X', G₀ = e X' := ⟨r2 _, (e_r2 _).symm⟩
    obtain ⟨H, rfl⟩ : ∃ X', H₀ = e X' := ⟨r2 _, (e_r2 _).symm⟩
    obtain ⟨c₁, ρ₁⟩ := ω₁
    obtain ⟨c₂, ρ₂⟩ := ω₂
    obtain ⟨P, rfl⟩ : ∃ X', c₁ = e X' := ⟨r2 _, (e_r2 _).symm⟩
    obtain ⟨Q, rfl⟩ : ∃ X', c₂ = e X' := ⟨r2 _, (e_r2 _).symm⟩
    simp only at hr₁ hr₂
    have hc := (indep_iff X Y Z).1 hind
    have hYZ := ne_of_cross hc
    -- the circumsphere
    obtain ⟨O, hO⟩ : ∃ O, (⟨![e X, e Y, e Z], hind⟩ : Affine.Triangle ℝ Pt).circumsphere.center
        = e O := ⟨r2 _, (e_r2 _).symm⟩
    have hR : 0 < (⟨![e X, e Y, e Z], hind⟩ : Affine.Triangle ℝ Pt).circumsphere.radius :=
      Affine.Simplex.circumradius_pos _
    set R := (⟨![e X, e Y, e Z], hind⟩ : Affine.Triangle ℝ Pt).circumsphere.radius with hRdef
    have hcs : (⟨![e X, e Y, e Z], hind⟩ : Affine.Triangle ℝ Pt).circumsphere = ⟨e O, R⟩ := by
      exact Sphere.ext hO rfl
    have hmem : ∀ i, (⟨![e X, e Y, e Z], hind⟩ : Affine.Triangle ℝ Pt).points i ∈
        (⟨e O, R⟩ : Sphere Pt) := fun i => hcs ▸ Affine.Simplex.mem_circumsphere _ i
    have hOX := (mem_sphere_e O X R hR).1 (hmem 0)
    have hOY := (mem_sphere_e O Y R hR).1 (hmem 1)
    have hOZ := (mem_sphere_e O Z R hR).1 (hmem 2)
    have hi : (⟨![e X, e Y, e Z], hind⟩ : Affine.Triangle ℝ Pt).incenter =
        e (B.incenter X Y Z) := incenter_tri X Y Z hind
    rw [hcs] at hT1 hT2
    have hD' := (onOpenSeg_iff Y D Z hYZ).2 hD
    have := hB X Y Z D O P Q E F G H R ρ₁ ρ₂ hc hD' hR hOX hOY hOZ hr₁
      ((tangent_iff P ρ₁ hr₁ D Z E).2 ⟨hE1, hE2⟩) ((tangent_iff P ρ₁ hr₁ D X F).2 ⟨hF1, hF2⟩)
      ((touches_iff O P R ρ₁ hR hr₁).1 hT1) hr₂
      ((tangent_iff Q ρ₂ hr₂ D Y G).2 ⟨hG1, hG2⟩) ((tangent_iff Q ρ₂ hr₂ D X H).2 ⟨hH1, hH2⟩)
      ((touches_iff O Q R ρ₂ hR hr₂).1 hT2)
    show Collinear ℝ {e P, T.incenter, e Q}
    rw [show T = ⟨![e X, e Y, e Z], hind⟩ from rfl, hi]
    exact (collinear_iff_cross P _ Q).2 this
