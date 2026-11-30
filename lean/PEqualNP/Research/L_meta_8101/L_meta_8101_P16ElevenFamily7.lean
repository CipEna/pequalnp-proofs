import PEqualNP.Research.L_meta_8101.L_meta_8101_P16TripleState
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10PureOnLarge
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Eleven9X11K7P1Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Eleven9X11K7P1Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Eleven9X11K7P1Q4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Eleven9X11K7P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Eleven9X11K7P2Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Eleven9X11K7P3Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Marker9X11K7P1Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Marker9X11K7P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Marker9X11K7P2Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Typed9X11K7P1Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Typed9X11K7P2Q2
namespace Cached8101.Cross.BlockBudget.P16ElevenFamily7
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns paired countTypes actual mixed
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def rows (p q:Nat):List (TypeCount×Caps):=if p=2 ∧ q=3 then P16Marker9X11K7P2Q3.rest else []
theorem checked {K f S c p q m D} (C:State K f S c 7 9 11 p q m D)
    (col:∀v∈core K.A K.B (!c),degree (core K.A K.B c) v≤3) (row:∀v∈core K.A K.B c,degree (core K.A K.B (!c)) v≤3)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15):(countTypes K f c,D)∈rows p q:=by
  have big:0<(paired f).card:=by rw [C.shared];decide
  have l:=positivePure K C.owns C.prefers c big;rw [C.pure] at l
  have r:=twoOnLargeCore K C.owns C.prefers C.tight (!c) (by rw [C.rightSize];decide) (by rw [C.shared] <;> decide);rw [C.otherPure] at r
  have parts:=partsCount K C.owns c;rw [C.pure,C.otherPure,C.mixedSize,C.shared] at parts
  have pick:(p=1 ∧ q=2) ∨ (p=1 ∧ q=3) ∨ (p=1 ∧ q=4) ∨ (p=2 ∧ q=2) ∨ (p=2 ∧ q=3) ∨ (p=3 ∧ q=2):=by omega
  rcases pick with h|h|h|h|h|h
  · obtain ⟨rfl,rfl⟩:=h
    have mm:m=2:=by omega
    subst m
    have z:=C.base3 col row Eleven911K7P1Q2.checked e
    have zz:=C.type3 col row P16Typed9X11K7P1Q2.checked z
    have result:=C.marker3 col row P16Marker9X11K7P1Q2.checked zz
    exact (List.not_mem_nil result).elim
  · obtain ⟨rfl,rfl⟩:=h
    have mm:m=1:=by omega
    subst m
    have z:=C.base3 col row Eleven911K7P1Q3.checked e
    exact (List.not_mem_nil z).elim
  · obtain ⟨rfl,rfl⟩:=h
    have mm:m=0:=by omega
    subst m
    have z:=C.base3 col row Eleven911K7P1Q4.checked e
    exact (List.not_mem_nil z).elim
  · obtain ⟨rfl,rfl⟩:=h
    have mm:m=1:=by omega
    subst m
    have z:=C.base3 col row Eleven911K7P2Q2.checked e
    have zz:=C.type3 col row P16Typed9X11K7P2Q2.checked z
    have result:=C.marker3 col row P16Marker9X11K7P2Q2.checked zz
    exact (List.not_mem_nil result).elim
  · obtain ⟨rfl,rfl⟩:=h
    have mm:m=0:=by omega
    subst m
    have z:=C.base3 col row Eleven911K7P2Q3.checked e
    have zz:=C.zeroRows rfl z
    have result:=C.marker3 col row P16Marker9X11K7P2Q3.checked zz
    exact result
  · obtain ⟨rfl,rfl⟩:=h
    have mm:m=0:=by omega
    subst m
    have z:=C.base3 col row Eleven911K7P3Q2.checked e
    exact (List.not_mem_nil z).elim
end Cached8101.Cross.BlockBudget.P16ElevenFamily7
#print axioms Cached8101.Cross.BlockBudget.P16ElevenFamily7.checked
