import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Test11
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Test21
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Test41
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Test01
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Test00
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Test30
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Test31
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Test60
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16ActualFilter
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA9
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA10
namespace Cached8101.Cross.BlockBudget.R16
open Filter16
attribute [local irreducible] SixCore.core near vertices pureSigns
theorem profile11 {K f S c} (C:State K f S c 6 10 9 2 2 0 ⟨6,3,4,2⟩) (R:ProfileRoute K f c) (F:FreeRoute K f c R):
    ∃i j,i≠j ∧ wanted 0 (back (pureItem R F i)) (back (pureItem R F j)):=by
  exact physical C R F BankA10.checked (by decide) (extra:=true) (by decide) P16Test11.checked
theorem impossible1 {K f S c} (C:State K f S c 6 9 10 2 2 0 ⟨6,4,3,2⟩):False:=by
  obtain ⟨R⟩:=getProfile K C.owns C.prefers (!c);obtain ⟨F⟩:=blockedFreeRoute K C.owns C.prefers R
  obtain ⟨_,_,_,none⟩:=profile11 C.flip R F
  exact none
theorem profile21 {K f S c} (C:State K f S c 6 10 9 2 2 0 ⟨6,4,4,1⟩) (R:ProfileRoute K f c) (F:FreeRoute K f c R):
    ∃i j,i≠j ∧ wanted 0 (back (pureItem R F i)) (back (pureItem R F j)):=by
  exact physical C R F BankA10.checked (by decide) (extra:=true) (by decide) P16Test21.checked
theorem impossible2 {K f S c} (C:State K f S c 6 9 10 2 2 0 ⟨6,4,4,1⟩):False:=by
  obtain ⟨R⟩:=getProfile K C.owns C.prefers (!c);obtain ⟨F⟩:=blockedFreeRoute K C.owns C.prefers R
  obtain ⟨_,_,_,none⟩:=profile21 C.flip R F
  exact none
theorem profile41 {K f S c} (C:State K f S c 6 10 9 2 2 0 ⟨7,4,4,0⟩) (R:ProfileRoute K f c) (F:FreeRoute K f c R):
    ∃i j,i≠j ∧ wanted 0 (back (pureItem R F i)) (back (pureItem R F j)):=by
  exact physical C R F BankA10.checked (by decide) (extra:=true) (by decide) P16Test41.checked
theorem impossible4 {K f S c} (C:State K f S c 6 9 10 2 2 0 ⟨7,4,4,0⟩):False:=by
  obtain ⟨R⟩:=getProfile K C.owns C.prefers (!c);obtain ⟨F⟩:=blockedFreeRoute K C.owns C.prefers R
  obtain ⟨_,_,_,none⟩:=profile41 C.flip R F
  exact none
theorem profile01 {K f S c} (C:State K f S c 6 10 9 2 2 0 ⟨6,3,3,3⟩) (R:ProfileRoute K f c) (F:FreeRoute K f c R):
    ∃i j,i≠j ∧ wanted 1 (back (pureItem R F i)) (back (pureItem R F j)):=by
  exact physical C R F BankA10.checked (by decide) (extra:=true) (by decide) P16Test01.checked
theorem profile00 {K f S c} (C:State K f S c 6 9 10 2 2 0 ⟨6,3,3,3⟩) (R:ProfileRoute K f c) (F:FreeRoute K f c R):
    ∃i j,i≠j ∧ wanted 2 (back (pureItem R F i)) (back (pureItem R F j)):=by
  exact physical C R F BankA9.checked (by decide) (extra:=false) (by decide) P16Test00.checked
theorem profile30 {K f S c} (C:State K f S c 6 9 10 2 2 0 ⟨6,5,4,0⟩) (R:ProfileRoute K f c) (F:FreeRoute K f c R):
    ∃i j,i≠j ∧ wanted 3 (back (pureItem R F i)) (back (pureItem R F j)):=by
  exact physical C R F BankA9.checked (by decide) (extra:=false) (by decide) P16Test30.checked
theorem profile31 {K f S c} (C:State K f S c 6 10 9 2 2 0 ⟨6,4,5,0⟩) (R:ProfileRoute K f c) (F:FreeRoute K f c R):
    ∃i j,i≠j ∧ wanted 4 (back (pureItem R F i)) (back (pureItem R F j)):=by
  exact physical C R F BankA10.checked (by decide) (extra:=false) (by decide) P16Test31.checked
theorem profile60 {K f S c} (C:State K f S c 7 9 10 2 3 0 ⟨10,0,3,2⟩) (R:ProfileRoute K f c) (F:FreeRoute K f c R):
    ∃i j,i≠j ∧ wanted 5 (back (pureItem R F i)) (back (pureItem R F j)):=by
  exact physical C R F BankA9.checked (by decide) (extra:=false) (by decide) P16Test60.checked
end Cached8101.Cross.BlockBudget.R16
#print axioms Cached8101.Cross.BlockBudget.R16.impossible4
