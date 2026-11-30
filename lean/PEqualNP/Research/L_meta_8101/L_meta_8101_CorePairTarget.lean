import PEqualNP.Research.L_meta_8101.L_meta_8101_CorePairOrdering
namespace Cached8101.CorePair
open SixCore (core coreMem)
variable {K : Candidate} {f : V → OperandId 20} {c : Bool} {s : Shape} (I : Index K f c s)

def targeted (d : Bool) (p y r : Nat) := g I d p r ∧ ¬ g I (!d) y r ∧
  ∀ q, q < s.n d → q ≠ p → g I d q r → adj I d q y

/-- Every actual opposite member of an unpaired owner needs its own
localized witness. Different targets may use different destinations. -/
theorem targetRoute (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (d : Bool) (i y : Nat) (hi : i < s.ex d) (hy : y < s.n (!d))
    (hit : g I (!d) y (s.base d+i)) : ∃ r, s.allowed d r ∧ targeted I d (s.k+i) y r := by
  classical
  let p := s.k+i
  have hp : p < s.n d := by dsimp only [p,Shape.n]; omega
  let x := I.v d p
  let z := I.v (!d) y
  have zo : z ∈ vertices K.A K.B (f x) := by simpa only [x,p,z,g,I.extra d i hi] using hit
  have cd : color z ≠ color x := (diff I d p y hp hy).symm
  obtain ⟨t,xt,dis,locate⟩ := backup K.disjoint K.width K.covers x {z} (fun a az => Finset.mem_singleton.mp az ▸ cd)
  have miss : z ∉ vertices K.A K.B t := fun h => Finset.disjoint_left.mp dis h (Finset.mem_singleton_self _)
  obtain ⟨r,hr,rt⟩ := destination I ho pref d p hp (mem_positions.mp xt) (fun e => miss (e ▸ zo))
  subst t
  refine ⟨r,hr,mem_positions.mp xt,miss,?_⟩
  intro q hq qp qr
  obtain ⟨a,az,adjacent⟩ := locate (I.v d q) qr ((vcol I d q hq).trans (vcol I d p hp).symm)
    (fun e => qp (I.inj d q p hq hp e))
  have az' : a = z := Finset.mem_singleton.mp az
  rw [az'] at adjacent
  exact adjacent
end Cached8101.CorePair
#print axioms Cached8101.CorePair.targetRoute

