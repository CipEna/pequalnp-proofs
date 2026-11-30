import PEqualNP.Research.L_meta_8101.L_meta_8101_P14ShapeTable
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Column0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Column1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Column2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Column3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Column4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Column5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Column6
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Column7
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Column8
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Column9
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Column10
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Column11
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Column12
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Column13
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Column14
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Column15
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Column16
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Column17
namespace Cached8101.Plane21
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
theorem normalizedShape (r:Fin L10.size) {B:Finset F} (n:B.card=10) (e:mass (pts L10[r]) B=15):
    ∃b,B=pts b ∧ ∃k:Fin 9,Embeds L10[r] b k:=by
  change Fin 18 at r
  fin_cases r
  · obtain ⟨m,mm,eq⟩:=columns screen0 n e
    refine ⟨m,eq,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mm
    rcases mm with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,shape1023_1047552⟩
    · exact ⟨0,shape1023_2079744⟩
    · exact ⟨1,shape1023_2087936⟩
    · exact ⟨2,shape1023_2092032⟩
    · exact ⟨3,shape1023_2094080⟩
    · exact ⟨2,shape1023_2095104⟩
  · obtain ⟨m,mm,eq⟩:=columns screen1 n e
    refine ⟨m,eq,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mm
    subst m
    exact ⟨4,shape1535_2095104⟩
  · obtain ⟨m,mm,eq⟩:=columns screen2 n e
    refine ⟨m,eq,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mm
    subst m
    exact ⟨5,shape2559_2093568⟩
  · exact (Nat.not_lt_of_ge (thresholdFloor (P:=pts 8703) (t:=3) n e) floor3).elim
  · exact (Nat.not_lt_of_ge (thresholdFloor (P:=pts 262655) (t:=2) n e) floor4).elim
  · obtain ⟨m,mm,eq⟩:=columns screen5 n e
    refine ⟨m,eq,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mm
    rcases mm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨6,shape33535_1029137⟩
    · exact ⟨6,shape33535_1029140⟩
    · exact ⟨7,shape33535_1029144⟩
    · exact ⟨6,shape33535_1029200⟩
    · exact ⟨6,shape33535_1029264⟩
    · exact ⟨6,shape33535_1029392⟩
    · exact ⟨6,shape33535_1029648⟩
    · exact ⟨6,shape33535_1031184⟩
    · exact ⟨6,shape33535_1045520⟩
    · exact ⟨6,shape33535_2077712⟩
  · exact (Nat.not_lt_of_ge (thresholdFloor (P:=pts 131839) (t:=2) n e) floor6).elim
  · exact (Nat.not_lt_of_ge (thresholdFloor (P:=pts 525055) (t:=2) n e) floor7).elim
  · exact (Nat.not_lt_of_ge (thresholdFloor (P:=pts 12543) (t:=3) n e) floor8).elim
  · obtain ⟨m,mm,eq⟩:=columns screen9 n e
    refine ⟨m,eq,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mm
    rcases mm with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨8,shape69887_1041936⟩
    · exact ⟨8,shape69887_1566224⟩
    · exact ⟨8,shape69887_1959440⟩
    · exact ⟨8,shape69887_2089488⟩
    · exact ⟨8,shape69887_2090000⟩
    · exact ⟨8,shape69887_2090496⟩
  · exact (Nat.not_lt_of_ge (thresholdFloor (P:=pts 82175) (t:=2) n e) floor10).elim
  · exact (Nat.not_lt_of_ge (thresholdFloor (P:=pts 278783) (t:=2) n e) floor11).elim
  · exact (Nat.not_lt_of_ge (thresholdFloor (P:=pts 196863) (t:=2) n e) floor12).elim
  · exact (Nat.not_lt_of_ge (thresholdFloor (P:=pts 655615) (t:=2) n e) floor13).elim
  · exact (Nat.not_lt_of_ge (thresholdFloor (P:=pts 12927) (t:=2) n e) floor14).elim
  · exact (Nat.not_lt_of_ge (thresholdFloor (P:=pts 37503) (t:=2) n e) floor15).elim
  · exact (Nat.not_lt_of_ge (thresholdFloor (P:=pts 344191) (t:=2) n e) floor16).elim
  · exact (Nat.not_lt_of_ge (thresholdFloor (P:=pts 721023) (t:=2) n e) floor17).elim
end Cached8101.Plane21
#print axioms Cached8101.Plane21.normalizedShape
