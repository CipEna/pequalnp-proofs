import PEqualNP.Research.L_meta_8101.L_meta_8101_P6SevenNineCoordinates
namespace Cached8101.SevenNine
open SixCore (core coreMem)
open Restricted
open SevenTenProjection (P A M mate line Diagram)
attribute [local irreducible] core vertices near omissions secondary
set_option maxHeartbeats 850000
variable {K : Candidate} {f : V→OperandId 20} {c} {fr : SmallFrame K f c} {n} {R : Ports K f c fr n} (I : Indices R)
noncomputable def omitAt (R : Ports K f c fr n) (i : A) :=
  if label R i∈secondary K f c fr.j then omissions K (!c) (label R i) else ∅
noncomputable def pencil (i : M) := if h : i.val<9 then near (vertex I ⟨i.val,h⟩) else omitAt R (aux 0)
theorem pm (p : P) (hp : p.val<7) : pencil I (mate p)=near (I.m ⟨p.val,hp⟩) := by
  simp only [pencil,show (mate p).val<9 by change p.val<9; omega,dif_pos]
  exact congrArg near (vm I p hp)
theorem pu (u : Fin 2) : pencil I (line (own u))=near (R.w u).val := by fin_cases u <;> rfl
theorem pv : pencil I (line (aux 0))=omitAt R (aux 0) := by rw [pencil,dif_neg (by decide : ¬(line (aux 0)).val<9)]
theorem ps : pencil I (line (aux 1))=near (R.w 0).val := rfl
theorem pencilsCross (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) {i j : M} (ne : i≠j) :
    (pencil I i ∩ pencil I j).card≤1 := by
  classical
  have cross (i : Fin 9) : (omitAt R (aux 0) ∩ near (vertex I i)).card≤1 := by
    dsimp only [omitAt]; rw [lz]; split
    · rename_i sq
      by_cases tag : i.val<7
      · simpa only [vertex,dif_pos tag] using NineAxes.crossOmissions K ho pref tight fr sq (I.taggedM ⟨i.val,tag⟩)
      · simpa only [vertex,dif_neg tag] using R.cross sq _ (R.w ⟨i.val-7,by have := i.isLt; omega⟩).property
    · simp
  dsimp only [pencil]; split <;> split
  · rename_i hi hj
    apply commonSmall
    exact fun eq => ne (Fin.ext (congrArg (fun x : Fin 9 => x.val) ((vinj I ho) eq)))
  · rename_i hi hj
    rw [Finset.inter_comm]; exact cross _
  · exact cross _
  · rename_i hi hj
    exact (ne (Fin.ext (by have := i.isLt; have := j.isLt; omega))).elim
end Cached8101.SevenNine
#print axioms Cached8101.SevenNine.pencilsCross
