import PEqualNP.Research.L_meta_8101.L_meta_8101_P10BlockDivisibility
namespace Cached8101.Cross
open ProfileRoute (h)
def JointProfile (K : Candidate) (f : V→OperandId 20) (c : Bool) : Prop :=
  ∀R : ProfileRoute K f c,∀G : ProfileRoute K f (!c),
    (∀t : Nat,0<t →
      (∑s∈labelsAll K f c,R.n s*(h K f c s-1))+
       (∑s∈labelsAll K f c,if h K f c s≤t then R.n s else 0)+
       (∑s∈labelsAll K f (!c),if t<G.n s then G.n s else 0)≤
         edges (tagged f c) (tagged f (!c))+(paired f).card) ∧
    ((∑s∈labelsAll K f (!c),G.n s*(h K f (!c) s-1))=edges (tagged f (!c)) (tagged f c) →
      (∀m∈tagged f (!c),G.n (G.toPacking.label m)=h K f (!c) (G.toPacking.label m)) →
      ∀r : Nat,(∀s∈labelsAll K f c,r∣R.n s) → ∀j,r∣G.n j)
theorem jointProfiles (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v)) (c) :
    JointProfile K f c:=fun R G => ⟨R.histogramBound G ho,fun sat full _ div => R.blockDivisibility G ho sat full div⟩

/-- Four pairs cannot refine two triples and a pair when those opposite
groups already consume every tagged crossing. The obstruction applies
whenever one opposite group has odd size. -/
theorem pairsCannotRefineTriple {K : Candidate} {f : V→OperandId 20} {c : Bool}
    (R : ProfileRoute K f c) (G : ProfileRoute K f (!c)) (ho : ∀v,Owns K.A K.B v (f v))
    (sat : (∑s∈labelsAll K f (!c),G.n s*(h K f (!c) s-1))=edges (tagged f (!c)) (tagged f c))
    (full : ∀m∈tagged f (!c),G.n (G.toPacking.label m)=h K f (!c) (G.toPacking.label m))
    (pairs : ∀s∈labelsAll K f c,R.n s=0 ∨ R.n s=2) {j} (triple : G.n j=3) : False := by
  have even (s) (sm : s∈labelsAll K f c) : 2∣R.n s:=by
    rcases pairs s sm with e|e <;> rw [e] <;> decide
  have impossible:=R.blockDivisibility G ho sat full even j
  rw [triple] at impossible
  exact (by decide : ¬2∣3) impossible
end Cached8101.Cross
#print axioms Cached8101.Cross.jointProfiles
#print axioms Cached8101.Cross.pairsCannotRefineTriple

