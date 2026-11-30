import PEqualNP.Defs
namespace Cached8101.Cross.Hall
abbrev I:=Fin 10
abbrev Rel:=I→I→Bool
def Visible (E:Rel) (Y:Finset I):Finset I:=Finset.univ.filter fun q=>∀y∈Y,E q y=false
def Common (E:Rel) (M S:Finset I):Finset I:=M.filter fun y=>∀q∈S,E q y=true
def Test (E:Rel) (W M X:Finset I) (k:Nat):Prop:=
  ∃S∈W.powerset,
   (∀p∈X,∃m∈M,∀q∈(if p∈S then S else W\S),q≠p → E q m=true) ∧
   k≤X.card+(Common E M S ∪ Common E M (W\S)).card
instance (E W M X k):Decidable (Test E W M X k):=by unfold Test;infer_instance

theorem necessary {E:Rel} {T W M:Finset I} (lab:I→Bool) (mate:I→I)
    (into:∀p∈T,mate p∈M) (inj:Set.InjOn mate ↑T)
    (force:∀q∈W,∀p∈T,lab q=lab p → q≠p → E q (mate p)=true):
    Test E W M (W∩T) T.card:=by
  classical
  let S:=W.filter (fun q=>lab q=true)
  refine ⟨S,Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_,?_⟩
  · intro p pm;obtain ⟨pw,pt⟩:=Finset.mem_inter.mp pm
    refine ⟨mate p,into p pt,?_⟩
    by_cases ps:p∈S
    · rw [if_pos ps];intro q qm ne
      exact force q (Finset.mem_filter.mp qm).1 p pt ((Finset.mem_filter.mp qm).2.trans (Finset.mem_filter.mp ps).2.symm) ne
    · rw [if_neg ps]; intro q qm ne
      obtain ⟨qw,qs⟩:=Finset.mem_sdiff.mp qm
      have p0:lab p=false:=Bool.eq_false_iff.mpr (fun h=>ps (Finset.mem_filter.mpr ⟨pw,h⟩))
      have q0:lab q=false:=Bool.eq_false_iff.mpr (fun h=>qs (Finset.mem_filter.mpr ⟨qw,h⟩))
      exact force q qw p pt (q0.trans p0.symm) ne
  · have sub:(T\W).image mate⊆Common E M S ∪ Common E M (W\S):=by
      intro y ym;obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp ym
      obtain ⟨pt,pw⟩:=Finset.mem_sdiff.mp pm
      cases val:lab p
      · apply Finset.mem_union_right _;apply Finset.mem_filter.mpr;refine ⟨into p pt,?_⟩
        intro q qm;obtain ⟨qw,qs⟩:=Finset.mem_sdiff.mp qm
        have q0:lab q=false:=Bool.eq_false_iff.mpr (fun h=>qs (Finset.mem_filter.mpr ⟨qw,h⟩))
        exact force q qw p pt (q0.trans val.symm) (fun eq=>pw (eq ▸ qw))
      · apply Finset.mem_union_left _;apply Finset.mem_filter.mpr;refine ⟨into p pt,?_⟩
        intro q qm;obtain ⟨qw,q1⟩:=Finset.mem_filter.mp qm
        exact force q qw p pt (q1.trans val.symm) (fun eq=>pw (eq ▸ qw))
    have sz:=Finset.card_le_card sub
    rw [Finset.card_image_of_injOn (inj.mono Finset.sdiff_subset)] at sz
    have cnt:=Finset.card_sdiff_add_card_inter T W
    rw [Finset.inter_comm T W] at cnt;omega
end Cached8101.Cross.Hall
#print axioms Cached8101.Cross.Hall.necessary
