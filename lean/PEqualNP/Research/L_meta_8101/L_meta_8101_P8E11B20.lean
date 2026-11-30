import PEqualNP.Research.L_meta_8101.L_meta_8101_P8EFinite
namespace Cached8101.CutEight.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g960 : G := {(1,2),(2,1),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,7),(8,0),(8,6)}
theorem n960 {P : G→Prop} (D : Theory P) : ¬P g960 :=
  lastNode D _ [0,1,3,5,7] [1,3,5] true false (by decide) (by decide) (by decide)
def g961 : G := {(1,7),(2,3),(3,2),(4,0),(5,6),(5,8),(6,5),(6,8),(7,1),(7,4),(8,4)}
theorem n961 {P : G→Prop} (D : Theory P) : ¬P g961 :=
  lastNode D _ [0,1,2,4,5] [1,2,5] true false (by decide) (by decide) (by decide)
def g962 : G := {(0,5),(1,2),(2,1),(3,4),(4,3),(5,7),(6,7),(6,8),(7,6),(7,8),(8,0)}
theorem n962 {P : G→Prop} (D : Theory P) : ¬P g962 :=
  lastNode D _ [0,1,3,5,6] [1,3,6] true false (by decide) (by decide) (by decide)
def g963 : G := {(1,0),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,0),(7,2),(8,1)}
theorem n963 {P : G→Prop} (D : Theory P) : ¬P g963 :=
  lastNode D _ [0,1,2,3,5] [2,3,5] true false (by decide) (by decide) (by decide)
def g964 : G := {(1,0),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,2),(7,6),(8,1)}
theorem n964 {P : G→Prop} (D : Theory P) : ¬P g964 :=
  lastNode D _ [0,1,2,3,5] [2,3,5] true false (by decide) (by decide) (by decide)
def g965 : G := {(0,7),(1,2),(2,1),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,7),(8,0)}
theorem n965 {P : G→Prop} (D : Theory P) : ¬P g965 :=
  lastNode D _ [0,1,3,5,7] [1,3,5] true false (by decide) (by decide) (by decide)
def g966 : G := {(0,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,1),(7,2),(8,4),(8,5)}
theorem n966 {P : G→Prop} (D : Theory P) : ¬P g966 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g967 : G := {(1,8),(2,6),(3,4),(4,3),(5,7),(6,2),(6,8),(7,1),(7,5),(8,5),(8,7)}
theorem n967 {P : G→Prop} (D : Theory P) : ¬P g967 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g968 : G := {(0,8),(1,0),(2,7),(3,4),(4,3),(5,6),(6,5),(7,2),(7,8),(8,5),(8,6)}
theorem n968 {P : G→Prop} (D : Theory P) : ¬P g968 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g969 : G := {(1,6),(2,3),(3,2),(4,5),(5,4),(6,1),(6,8),(7,7),(7,8),(8,4),(8,5)}
theorem n969 {P : G→Prop} (D : Theory P) : ¬P g969 :=
  lastNode D _ [0,1,2,4,7] [0,1,2] true false (by decide) (by decide) (by decide)
def g970 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(8,4),(8,5)}
theorem n970 {P : G→Prop} (D : Theory P) : ¬P g970 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g971 : G := {(1,8),(2,6),(3,5),(4,7),(5,3),(5,8),(6,2),(7,4),(7,6),(8,4),(8,7)}
theorem n971 {P : G→Prop} (D : Theory P) : ¬P g971 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g972 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,1),(7,2),(8,4),(8,5)}
theorem n972 {P : G→Prop} (D : Theory P) : ¬P g972 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g973 : G := {(1,7),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(8,4),(8,5)}
theorem n973 {P : G→Prop} (D : Theory P) : ¬P g973 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g974 : G := {(0,8),(1,6),(2,3),(3,2),(4,5),(5,4),(6,1),(6,8),(7,7),(8,4),(8,5)}
theorem n974 {P : G→Prop} (D : Theory P) : ¬P g974 :=
  lastNode D _ [0,1,2,4,7] [0,1,2] true false (by decide) (by decide) (by decide)
def g975 : G := {(0,8),(2,6),(3,4),(4,3),(5,7),(6,2),(6,8),(7,1),(7,5),(8,5),(8,7)}
theorem n975 {P : G→Prop} (D : Theory P) : ¬P g975 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g976 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(7,7),(8,4),(8,5)}
theorem n976 {P : G→Prop} (D : Theory P) : ¬P g976 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g977 : G := {(1,0),(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(7,2),(7,8),(8,5),(8,6)}
theorem n977 {P : G→Prop} (D : Theory P) : ¬P g977 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g978 : G := {(2,3),(3,2),(4,7),(5,6),(5,8),(6,5),(6,8),(7,1),(7,4),(8,4),(8,7)}
theorem n978 {P : G→Prop} (D : Theory P) : ¬P g978 :=
  lastNode D _ [0,1,2,4,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g979 : G := {(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,1),(7,2),(8,3),(8,4)}
theorem n979 {P : G→Prop} (D : Theory P) : ¬P g979 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g980 : G := {(1,0),(2,3),(3,2),(4,5),(5,4),(6,7),(6,8),(7,6),(7,8),(8,4),(8,5)}
theorem n980 {P : G→Prop} (D : Theory P) : ¬P g980 :=
  lastNode D _ [0,1,2,4,6] [1,2,6] true false (by decide) (by decide) (by decide)
def g981 : G := {(1,2),(2,1),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,7),(8,3),(8,4)}
theorem n981 {P : G→Prop} (D : Theory P) : ¬P g981 :=
  lastNode D _ [0,1,3,5,7] [0,1,5] true false (by decide) (by decide) (by decide)
def g982 : G := {(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,2),(7,7),(8,3),(8,4)}
theorem n982 {P : G→Prop} (D : Theory P) : ¬P g982 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g983 : G := {(2,6),(3,7),(4,5),(4,8),(5,4),(5,8),(6,2),(7,3),(7,6),(8,3),(8,7)}
theorem n983 {P : G→Prop} (D : Theory P) : ¬P g983 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g984 : G := {(1,7),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,2),(8,3),(8,4)}
theorem n984 {P : G→Prop} (D : Theory P) : ¬P g984 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g985 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(5,8),(6,3),(7,2),(7,6),(8,1),(8,5)}
theorem n985 {P : G→Prop} (D : Theory P) : ¬P g985 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g986 : G := {(1,7),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(8,1),(8,6)}
theorem n986 {P : G→Prop} (D : Theory P) : ¬P g986 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g987 : G := {(1,0),(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(7,2),(7,8),(8,1),(8,7)}
theorem n987 {P : G→Prop} (D : Theory P) : ¬P g987 :=
  lastNode D _ [0,1,2,3,5] [2,3,5] true false (by decide) (by decide) (by decide)
def g988 : G := {(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(6,8),(7,1),(7,2),(8,5),(8,6)}
theorem n988 {P : G→Prop} (D : Theory P) : ¬P g988 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g989 : G := {(0,8),(2,7),(3,4),(4,3),(5,6),(6,5),(6,8),(7,1),(7,2),(8,5),(8,6)}
theorem n989 {P : G→Prop} (D : Theory P) : ¬P g989 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g990 : G := {(0,8),(1,0),(2,3),(3,2),(4,5),(5,4),(6,7),(7,6),(7,8),(8,6),(8,7)}
theorem n990 {P : G→Prop} (D : Theory P) : ¬P g990 :=
  lastNode D _ [0,1,2,4,6] [1,2,4] true false (by decide) (by decide) (by decide)
def g991 : G := {(1,2),(2,1),(3,4),(4,3),(5,6),(6,5),(6,8),(7,7),(7,8),(8,5),(8,6)}
theorem n991 {P : G→Prop} (D : Theory P) : ¬P g991 :=
  lastNode D _ [0,1,3,5,7] [0,1,3] true false (by decide) (by decide) (by decide)
def g992 : G := {(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(6,8),(7,2),(7,7),(8,5),(8,6)}
theorem n992 {P : G→Prop} (D : Theory P) : ¬P g992 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g993 : G := {(0,8),(1,2),(2,1),(3,4),(4,3),(5,6),(6,5),(6,8),(7,7),(8,5),(8,6)}
theorem n993 {P : G→Prop} (D : Theory P) : ¬P g993 :=
  lastNode D _ [0,1,3,5,7] [0,1,3] true false (by decide) (by decide) (by decide)
def g994 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(5,8),(6,3),(7,2),(7,6),(8,4),(8,5)}
theorem n994 {P : G→Prop} (D : Theory P) : ¬P g994 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g995 : G := {(1,7),(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(6,8),(7,2),(8,5),(8,6)}
theorem n995 {P : G→Prop} (D : Theory P) : ¬P g995 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g996 : G := {(1,0),(1,8),(2,3),(3,2),(4,5),(5,4),(6,7),(7,6),(7,8),(8,6),(8,7)}
theorem n996 {P : G→Prop} (D : Theory P) : ¬P g996 :=
  lastNode D _ [0,1,2,4,6] [1,2,4] true false (by decide) (by decide) (by decide)
def g997 : G := {(0,8),(1,7),(2,7),(3,4),(4,3),(5,6),(6,5),(6,8),(7,2),(8,5),(8,6)}
theorem n997 {P : G→Prop} (D : Theory P) : ¬P g997 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g998 : G := {(0,8),(1,0),(2,7),(3,4),(4,3),(5,6),(6,5),(7,2),(7,8),(8,1),(8,7)}
theorem n998 {P : G→Prop} (D : Theory P) : ¬P g998 :=
  lastNode D _ [0,1,2,3,5] [2,3,5] true false (by decide) (by decide) (by decide)
def g999 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(5,8),(6,3),(7,2),(7,6),(8,0),(8,5)}
theorem n999 {P : G→Prop} (D : Theory P) : ¬P g999 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g1000 : G := {(1,7),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(8,0),(8,6)}
theorem n1000 {P : G→Prop} (D : Theory P) : ¬P g1000 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g1001 : G := {(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,1),(7,2),(8,5),(8,6)}
theorem n1001 {P : G→Prop} (D : Theory P) : ¬P g1001 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g1002 : G := {(1,0),(2,3),(3,2),(4,5),(5,4),(6,7),(6,8),(7,6),(7,8),(8,6),(8,7)}
theorem n1002 {P : G→Prop} (D : Theory P) : ¬P g1002 :=
  lastNode D _ [0,1,2,4,6] [1,2,4] true false (by decide) (by decide) (by decide)
def g1003 : G := {(1,2),(2,1),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,7),(8,5),(8,6)}
theorem n1003 {P : G→Prop} (D : Theory P) : ¬P g1003 :=
  lastNode D _ [0,1,3,5,7] [0,1,3] true false (by decide) (by decide) (by decide)
def g1004 : G := {(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,2),(7,7),(8,5),(8,6)}
theorem n1004 {P : G→Prop} (D : Theory P) : ¬P g1004 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g1005 : G := {(2,7),(3,6),(4,5),(4,8),(5,4),(5,8),(6,3),(7,2),(7,6),(8,4),(8,5)}
theorem n1005 {P : G→Prop} (D : Theory P) : ¬P g1005 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g1006 : G := {(1,7),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,2),(8,5),(8,6)}
theorem n1006 {P : G→Prop} (D : Theory P) : ¬P g1006 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g1007 : G := {(2,7),(3,6),(4,5),(4,8),(5,4),(5,8),(6,3),(7,2),(7,6),(8,1),(8,5)}
theorem n1007 {P : G→Prop} (D : Theory P) : ¬P g1007 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
end Cached8101.CutEight.Certificate
