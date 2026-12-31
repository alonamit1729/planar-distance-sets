module

public import Application.PlaneLimit
public import Application.RowVolume
public import Application.JointMoment
import Application.TwoRowVolume

/-!
# Equivalence of the limiting point law to Lebesgue measure

This conclusion of §3.5 starts from the first independence condition
and nonconstant columns. The second, endpoint independence condition
is not used.
-/

public section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open MeasureTheory Metric Filter Topology
namespace PriceEntropy
variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "Y" => V × V
local notation "T" => (Y) × PlaneForm K
local notation "σ" => (uniformDirections K : Measure Z)

/-- The absolute continuity step of the rigidity lemma, in both directions. -/
theorem point_volume_equiv {P : Measure T} [IsProbabilityMeasure P]
    {ν : Measure Y} [IsProbabilityMeasure ν] {γ : Measure (Z × V)}
    [IsProbabilityMeasure γ] (hν : P.map Prod.fst = ν)
    (hi : (planeDraw P).map planeLabels = γ.prod γ)
    (hn : ∀ a : V, a ≠ 0 → ∀ z : V, ¬ ∀ᵐ y ∂ν, columnOperator y a = z) :
    ν ≪ volume ∧ (volume : Measure Y) ≪ ν := by
  have hv := ae_rowLaw_volume hν hi hn
  obtain ⟨⟨u,v⟩,huv,hp,h₁,h₂⟩ := ((ae_distinct_pair K).and
    ((ae_twoRowLaw_equiv hν hi).and ((Measure.quasiMeasurePreserving_fst.ae hv).and
      (Measure.quasiMeasurePreserving_snd.ae hv)))).exists
  have := rowLaw_prob ν v
  exact point_equiv_of_rows huv (hp.1.trans (h₁.1.prod h₂.1))
    ((h₁.2.prod h₂.2).trans hp.2)

namespace BlockLaw
variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Nonempty (ι n)]
  {W : ℕ → Finset (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ)}
  {d : ℕ → ℕ} {Q : ∀ n, BlockLaw K (ι n)}

/-- Near equality alone forces the existence of a normalized limiting
point law equivalent to volume, with the exact conditional draw and
product of graph labels, and the joint measure identity behind (3.12). -/
theorem NearEquality.volume_subsequence (h : NearEquality Q W d atTop) :
    ∃ (k : ℕ) (N : ∀ n : ℕ, (Q (n+k)).Normalization) (φ : ℕ → ℕ)
      (ν : ProbabilityMeasure Y) (P : ProbabilityMeasure T) (γ : ProbabilityMeasure (Z × V)),
      StrictMono φ ∧
      Tendsto (fun n => (Q (φ n+k)).pointLaw.map
        (affineColumns (N (φ n)).A (N (φ n)).R (N (φ n)).T)) atTop (𝓝 ν) ∧
      (P : Measure T).map Prod.fst = (ν : Measure Y) ∧
      (ν : Measure Y) ≪ volume ∧ (volume : Measure Y) ≪ (ν : Measure Y) ∧
      (planeDraw (P : Measure T)).map Prod.fst = (P : Measure T) ∧
      (planeDraw (P : Measure T)).map planeLabels = (γ : Measure (Z × V)).prod γ ∧
      (γ : Measure (Z × V)) ≪ (σ).prod (volume : Measure V) ∧
      (σ).prod (volume : Measure V) ≪ (γ : Measure (Z × V)) ∧
      (((σ).prod σ).prod (volume : Measure Y)).withDensity (labelMoment γ) =
        (((P : Measure T).prod ((σ).prod σ)).withDensity formMoment).map forgetForm := by
  obtain ⟨k,N,φ,ν,P,γ,hφ,hν,he,hn,hP,hi⟩ := h.plane_subsequence
  obtain ⟨h₁,h₂⟩ := point_volume_equiv he hi hn
  obtain ⟨h₃,h₄⟩ := label_volume_equiv he hi hn
  exact ⟨k,N,φ,ν,P,γ,hφ,hν,he,h₁,h₂,hP,hi,h₃,h₄,joint_moment_identity he hi hn⟩

end BlockLaw
end PriceEntropy
