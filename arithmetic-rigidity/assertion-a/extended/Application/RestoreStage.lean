module

public import Application.ChartStage
public import Application.NormalizeChart

/-! # Recovering a stage after the width test -/

public section
open Filter Real Finset
namespace PriceEntropy

/-- Before reconditioning, the chart has detectable width on every
half-size subset of the bounded sample. -/
@[expose] def WideChart {Y ι : Type*} [Fintype Y] {m : ℕ}
    (L : ℝ) (J : Finset (ℂ × ℂ)) (V : ι → Y → ℂ) (r : ι → ↥J → ℂ)
    (S : Finset Y) (G : Finset ↥J) (idx : Fin m → ι) : Prop :=
  let n := (Fintype.card Y:ℝ)
  let R := (log L)^400
  let Z := fun x i => V (idx i) x
  ∃ (T : (Fin m → ℂ) ≃L[ℂ] (Fin m → ℂ)) (c : Fin m → ℂ)
    (M : ↥G → (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)),
    let v := fun x => T (Z x) + c
    (∀ i j, i < j → T (Pi.single j 1) i = 0) ∧
    (∀ x ∈ S, ‖v x‖ ≤ exp (10*R)) ∧
    (∀ j, ‖M j‖ ≤ exp (20*R)) ∧
    (∀ j x, M j (T x) = T ((fun i => r (idx i) j.val)*x)) ∧
    ∀ S' ⊆ S, n ≤ 2*S'.card → ∀ g : (Fin m → ℂ) →L[ℂ] ℂ, ‖g‖ = 1 →
      ∃ x ∈ S', ∃ y ∈ S', exp (-20*R) ≤ ‖g (v x)-g (v y)‖

set_option maxHeartbeats 1200000 in
/-- Obtain the data for the next extension, keeping the grid on its
original sample and extending the family by zero outside the good set. -/
theorem eventually_restore_stage {A B D₀ : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hSS : SpatialBound B) (hTwo : SpatialTwoRichBound D₀) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y ι : Type*} [Fintype Y] [DecidableEq Y] [Fintype ι]
      {m : ℕ} (z : Y → ℂ) (V : ι → Y → ℂ) (P S : Finset Y)
      (D : Finset (Y × Y)) (U : Finset ((Y × Y) × (Y × Y))),
      let n := (Fintype.card Y:ℝ)
      let W := log L
      let K₀ := exp (L^(3/20:ℝ))
      let J := middleMotions z K₀
      ∀ (r : ι → ↥J → ℂ) (G : Finset ↥J) (idx : Fin m → ι),
      L = log (2*n) → 2 ≤ n → Function.Injective z →
      ((segmentLengths z).card:ℝ) ≤ n/(L^(9/20:ℝ)) →
      1 ≤ m → m ≤ Fintype.card ι → (Fintype.card ι:ℝ) ≤ W^10 →
      CommonCoordinates z L J V r P → S ⊆ P → 7*n ≤ 8*S.card →
      (D.card:ℝ) ≤ Fintype.card ι*n^2*exp (-W^3) →
      (U.card:ℝ) ≤ A*L^(4/25:ℝ)*n^3 →
      (∀ j ∈ G, ∀ i, r i j ≠ 0 ∧ |log ‖r i j‖| ≤ 2071*W^3) →
      ChartCoverage z J r D S U G → WideChart L J V r S G idx →
      ∃ S' ⊆ S, ∃ G' ⊆ G, ∃ U' : Finset ((Y × Y) × (Y × Y)),
        (S.card:ℝ)-S'.card ≤ n/L^(7/50:ℝ) + n/L^(3/200:ℝ) + n*exp (-10*W^100) ∧
        (U'.card:ℝ) ≤ U.card + 2*n^3 ∧ ChartCoverage z J r D S' U' G' ∧
        ChartStage z L J V r S' G' idx := by
  classical
  filter_upwards [eventually_normalize_chart hA hB hSS hTwo] with L h
  intro Y ι _ _ _ m z V P S D U n W K₀ J r G idx hL hn hz hd hm hm' hr hco hS hs hD hU hl hc hw
  obtain ⟨T,c,M,ht,hv,hM,hi,hw'⟩ := hw
  obtain ⟨E,hE,S',hS',G',hG',U',hs',hu',hc',hx,hx',hp,hlow,hdeg,
    T',c',M',ht',hv',hclose,hdisks,hM',hi',hact⟩ :=
    h z V P S D U r G idx T c M hL hn hz hd hm hm' hr hco hS hs hD hU hl hc ht hv hM hi hw'
  let N := fun j : ↥J => if hj : j ∈ G' then M' ⟨j,hj⟩ else 0
  have hN (j : ↥J) (hj : j ∈ G') : N j = M' ⟨j,hj⟩ := by simp only [N, hj, ↓reduceDIte]
  let f := fun y => Complex.expGrid (gridWeights W m) (T (fun i => V (idx i) y) + c)
  refine ⟨S',hS'.trans hE,G',hG',U',hs',hu',hc',E,f,hS',hx,hx',hp,hlow,hdeg,
    T',c',N,ht',hv',hclose,hdisks,?_,?_,?_⟩
  · intro j hj
    rw [hN j hj]
    exact hM' ⟨j,hj⟩
  · intro j hj
    rw [hN j hj]
    exact hi' ⟨j,hj⟩
  · intro j hj
    rw [hN j hj]
    exact hact ⟨j,hj⟩

end PriceEntropy
