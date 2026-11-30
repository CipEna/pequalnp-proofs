import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Threshold
namespace Cached8101.Cross.ProfileRoute
variable {K : Candidate} {f : V→OperandId 20} {c : Bool}

theorem countLabels (R : ProfileRoute K f c) (test : OperandId 20→Prop) [DecidablePred test] :
    (∑s∈labelsAll K f c,if test s then R.n s else 0)=((tagged f c).filter (fun p => test (R.toPacking.label p))).card := by
  classical
  let T:=tagged f c; let J:=labelsAll K f c
  let hit (p : V) : Nat:=if test (R.toPacking.label p) then 1 else 0
  have byGroup (s) (sm : s∈J) : (if test s then R.n s else 0)=∑p∈R.toPacking.group s,hit p:=by
    have move (p) (pg : p∈R.toPacking.group s) : (if test s then 1 else 0 : Nat)=hit p:=by
      unfold hit; rw [(Finset.mem_filter.mp pg).2]
    calc
      _ = ∑_p∈R.toPacking.group s,(if test s then 1 else 0 : Nat) := by
        by_cases y : test s <;> simp [y,n]
      _ = _ := Finset.sum_congr rfl move
  have fold:=Finset.sum_congr rfl byGroup
  have map : (T : Set V).MapsTo R.toPacking.label ↑J:=fun p pt => R.toPacking.labels p pt
  unfold Packing.group at fold; rw [Finset.sum_fiberwise_of_maps_to map] at fold
  calc
    _ = ∑p∈T,hit p := fold
    _ = _ := by simp [T,hit,Finset.sum_boole]

/-- Coefficients are indexed only by each sign's routed and holding multiplicities.
The two terms from opposite shores still constrain the very same mate bijection. -/
theorem histogramBound (R : ProfileRoute K f c) (G : ProfileRoute K f (!c))
    (ho : ∀v,Owns K.A K.B v (f v)) (t : Nat) (positive : 0<t) :
    (∑s∈labelsAll K f c,R.n s*(h K f c s-1))+
     (∑s∈labelsAll K f c,if h K f c s≤t then R.n s else 0)+
     (∑s∈labelsAll K f (!c),if t<G.n s then G.n s else 0)≤
       edges (tagged f c) (tagged f (!c))+(paired f).card := by
  rw [R.countLabels (fun s => h K f c s≤t),G.countLabels (fun s => t<G.n s)]
  exact R.thresholdCost G ho t positive
end Cached8101.Cross.ProfileRoute
#print axioms Cached8101.Cross.ProfileRoute.histogramBound

