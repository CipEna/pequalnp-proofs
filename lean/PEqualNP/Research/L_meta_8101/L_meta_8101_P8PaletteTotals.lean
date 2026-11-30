import PEqualNP.Research.L_meta_8101.L_meta_8101_P8ThreeTable
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8PaletteCells
namespace Cached8101.Cross.Palette
open ProfileSeven (Box Score)
attribute [local irreducible] near
set_option maxHeartbeats 750000
variable {n : Nat} {A T B M : Finset V} (D : Palette n A T B M)
def box (j : Fin n) : Box := ⟨(D.t j).card,(D.a j).card,(D.b j).card⟩
theorem totals :
    (∑j,(D.box j).t)=T.card ∧ (∑j,(D.box j).a)=(clearOf T (B \ M)).card ∧
    (∑j,(D.box j).b)=(clearOf (A \ T) (B \ M)).card ∧
    (∑j,(D.box j).z)≤edges (clearOf T (B \ M)) M ∧
    (∑j,(D.box j).d)≤edges (clearOf T (B \ M)) (M \ clearOf M (A \ T)) ∧
    (∑j,(D.box j).y)≤edges (A \ T) M := by
  have v:=Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (D.block j).tightCost.1)
  have u:=Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (D.block j).cost.2)
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun j _ => D.dirtyCharge j)
  exact ⟨fiberCard _ _,fiberCard _ _,fiberCard _ _,v.trans (fiberEdges _ _ _).le,
    h.trans (fiberEdges _ _ _).le,u.trans (fiberEdges _ _ _).le⟩

theorem boxAllowed (tc : T.card≤7) (uc : (A \ T).card≤2) (row : ∀q∈A,degree B q≤2)
    (col : ∀m∈B,degree A m≤2) (j : Fin n) : ProfileSeven.allowed (D.box j) := by
  have tt : D.t j⊆T:=Finset.filter_subset _ _
  have uu : D.u j⊆A \ T:=Finset.filter_subset _ _
  have ua : A \ T⊆A:=Finset.sdiff_subset
  have lim:=(D.block j).limits A (tt.trans D.tagA) (uu.trans ua)
    (fun q qm => (Packing.degreeMono D.tagB q).trans (row q qm)) (fun y ym => col y (D.tagB ym))
  exact ⟨(Finset.card_le_card tt).trans tc,Finset.card_le_card (D.aSub j),
    (Finset.card_le_card ((D.bSub j).trans uu)).trans uc,lim⟩

theorem sum3 (v : Fin 3 → Nat) : (∑j,v j)=v 0+v 1+v 2 := by simp [Fin.sum_univ_succ,Nat.add_assoc]

structure Record (A T B M : Finset V) (s : Score) : Prop where
  z : s.z≤edges (clearOf T (B \ M)) M
  d : s.d≤edges (clearOf T (B \ M)) (M \ clearOf M (A \ T))
  x : s.x≤edges T (B \ M)
  y : s.y≤edges (A \ T) M
  w : s.w≤edges (A \ T) (B \ M)
theorem sevenData (D : Palette 3 A T B M)
    (tc : T.card=7) (uc : (A \ T).card=2) (row : ∀q∈A,degree B q≤2) (col : ∀m∈B,degree A m≤2)
    (budget : edges A B≤11) (xCap : edges A (B \ M)≤4) (yCap : edges (A \ T) B≤4) :
    ∃s∈ProfileSeven.scores,Record A T B M s := by
  let F:=D.box
  let s:=ProfileSeven.combine (F 0) (F 1) (F 2)
  obtain ⟨ts,as',bs,z,d,y⟩:=D.totals
  rw [sum3] at ts as' bs z d y
  have x:=missedCost T (B \ M)
  have w:=missedCost (A \ T) (B \ M)
  have bcard := Finset.card_le_card (Finset.sdiff_subset : clearOf (A \ T) (B \ M)⊆A \ T)
  change (clearOf (A \ T) (B \ M)).card≤(A \ T).card at bcard
  have lt : s.x≤edges T (B \ M):=by
    change 7-((D.box 0).a+(D.box 1).a+(D.box 2).a)≤_
    omega
  have ww : s.w≤edges (A \ T) (B \ M):=by
    change 2-((D.box 0).b+(D.box 1).b+(D.box 2).b)≤_
    omega
  have R : Record A T B M s:=⟨z,d,lt,y,ww⟩
  have zt:=z.trans (edgesMono (Finset.sdiff_subset : clearOf T (B \ M)⊆T) (Finset.Subset.refl _))
  change s.z≤edges T M at zt
  change s.y≤_ at y
  have a0:=splitShore D.tagA M
  have a1:=splitShore D.tagA (B \ M)
  have a2 : edges A (B \ M)+edges A M=edges A B:=Finset.sum_sdiff D.tagB
  have a3 : edges (A \ T) (B \ M)+edges (A \ T) M=edges (A \ T) B:=Finset.sum_sdiff D.tagB
  have good (j) := D.boxAllowed tc.le uc.le row col j
  exact ⟨s,ProfileSeven.scoreMem (good 0) (good 1) (good 2) (ts.trans tc) (by omega) _ rfl
    (by omega) (by omega) (by omega),R⟩
end Cached8101.Cross.Palette
#print axioms Cached8101.Cross.Palette.sevenData

