import PEqualNP.Research.L_meta_8101.L_meta_8101_P8EFinite
namespace Cached8101.CutEight.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g912 : G := {(1,7),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,0),(7,2),(8,1)}
theorem n912 {P : G→Prop} (D : Theory P) : ¬P g912 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g913 : G := {(1,7),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,2),(8,1),(8,4)}
theorem n913 {P : G→Prop} (D : Theory P) : ¬P g913 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g914 : G := {(0,7),(1,6),(2,6),(3,4),(4,3),(5,7),(5,8),(6,2),(7,5),(7,8),(8,1)}
theorem n914 {P : G→Prop} (D : Theory P) : ¬P g914 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g915 : G := {(0,6),(1,6),(2,3),(3,2),(4,5),(4,8),(5,4),(5,8),(6,1),(7,7),(8,0)}
theorem n915 {P : G→Prop} (D : Theory P) : ¬P g915 :=
  lastNode D _ [0,1,2,4,7] [1,2,4] true false (by decide) (by decide) (by decide)
def g916 : G := {(1,7),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,2),(7,6),(8,1)}
theorem n916 {P : G→Prop} (D : Theory P) : ¬P g916 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g917 : G := {(1,7),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,2),(8,1),(8,6)}
theorem n917 {P : G→Prop} (D : Theory P) : ¬P g917 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g918 : G := {(1,5),(2,7),(3,5),(4,6),(4,8),(5,3),(6,4),(6,8),(7,2),(7,6),(8,1)}
theorem n918 {P : G→Prop} (D : Theory P) : ¬P g918 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g919 : G := {(1,7),(2,7),(3,6),(4,5),(4,8),(5,4),(5,8),(6,3),(7,2),(7,6),(8,1)}
theorem n919 {P : G→Prop} (D : Theory P) : ¬P g919 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g920 : G := {(1,6),(2,7),(3,6),(4,5),(4,8),(5,4),(5,8),(6,3),(7,2),(7,7),(8,1)}
theorem n920 {P : G→Prop} (D : Theory P) : ¬P g920 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g921 : G := {(2,7),(3,6),(4,5),(4,8),(5,4),(5,8),(6,3),(7,2),(7,6),(8,1),(8,3)}
theorem n921 {P : G→Prop} (D : Theory P) : ¬P g921 :=
  lastNode D _ [0,1,2,3,4] [0,2,4] true false (by decide) (by decide) (by decide)
def g922 : G := {(2,6),(3,7),(4,5),(4,8),(5,4),(5,8),(6,2),(7,3),(7,6),(8,1),(8,3)}
theorem n922 {P : G→Prop} (D : Theory P) : ¬P g922 :=
  lastNode D _ [0,1,2,3,4] [0,2,4] true false (by decide) (by decide) (by decide)
def g923 : G := {(2,3),(3,2),(4,7),(5,6),(5,8),(6,5),(6,8),(7,1),(7,4),(8,0),(8,4)}
theorem n923 {P : G→Prop} (D : Theory P) : ¬P g923 :=
  lastNode D _ [0,1,2,4,5] [1,2,5] true false (by decide) (by decide) (by decide)
def g924 : G := {(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,1),(7,2),(8,0),(8,4)}
theorem n924 {P : G→Prop} (D : Theory P) : ¬P g924 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g925 : G := {(2,3),(3,2),(4,7),(5,6),(5,8),(6,5),(6,8),(7,4),(7,7),(8,1),(8,4)}
theorem n925 {P : G→Prop} (D : Theory P) : ¬P g925 :=
  lastNode D _ [0,1,2,4,5] [0,2,5] true false (by decide) (by decide) (by decide)
def g926 : G := {(1,4),(2,3),(3,2),(4,1),(5,6),(5,8),(6,5),(6,8),(7,7),(8,0),(8,4)}
theorem n926 {P : G→Prop} (D : Theory P) : ¬P g926 :=
  lastNode D _ [0,1,2,5,7] [1,2,5] true false (by decide) (by decide) (by decide)
def g927 : G := {(1,7),(2,3),(3,2),(4,7),(5,6),(5,8),(6,5),(6,8),(7,4),(8,1),(8,4)}
theorem n927 {P : G→Prop} (D : Theory P) : ¬P g927 :=
  lastNode D _ [0,1,2,4,5] [0,2,5] true false (by decide) (by decide) (by decide)
def g928 : G := {(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,2),(7,7),(8,1),(8,4)}
theorem n928 {P : G→Prop} (D : Theory P) : ¬P g928 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g929 : G := {(1,0),(2,5),(3,4),(4,3),(5,2),(6,7),(6,8),(7,6),(7,8),(8,1),(8,5)}
theorem n929 {P : G→Prop} (D : Theory P) : ¬P g929 :=
  lastNode D _ [0,1,2,3,6] [2,3,6] true false (by decide) (by decide) (by decide)
def g930 : G := {(1,7),(2,3),(3,2),(4,7),(5,6),(5,8),(6,5),(6,8),(7,4),(8,0),(8,4)}
theorem n930 {P : G→Prop} (D : Theory P) : ¬P g930 :=
  lastNode D _ [0,1,2,4,5] [1,2,5] true false (by decide) (by decide) (by decide)
def g931 : G := {(2,7),(3,6),(4,5),(4,8),(5,4),(5,8),(6,3),(6,7),(7,1),(7,2),(8,0)}
theorem n931 {P : G→Prop} (D : Theory P) : ¬P g931 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g932 : G := {(1,6),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,0),(7,2),(8,1)}
theorem n932 {P : G→Prop} (D : Theory P) : ¬P g932 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g933 : G := {(1,7),(2,6),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,1),(7,2),(8,0)}
theorem n933 {P : G→Prop} (D : Theory P) : ¬P g933 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g934 : G := {(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,1),(7,2),(8,0),(8,7)}
theorem n934 {P : G→Prop} (D : Theory P) : ¬P g934 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g935 : G := {(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,1),(7,2),(8,0),(8,6)}
theorem n935 {P : G→Prop} (D : Theory P) : ¬P g935 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g936 : G := {(2,7),(3,6),(4,5),(4,8),(5,4),(5,8),(6,3),(6,5),(7,1),(7,2),(8,0)}
theorem n936 {P : G→Prop} (D : Theory P) : ¬P g936 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g937 : G := {(2,7),(3,6),(4,5),(4,8),(5,4),(5,8),(6,1),(6,3),(7,2),(7,7),(8,0)}
theorem n937 {P : G→Prop} (D : Theory P) : ¬P g937 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g938 : G := {(2,5),(3,4),(3,8),(4,3),(4,8),(5,2),(6,5),(6,7),(7,1),(7,6),(8,0)}
theorem n938 {P : G→Prop} (D : Theory P) : ¬P g938 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g939 : G := {(2,5),(3,4),(3,8),(4,3),(4,8),(5,2),(6,5),(6,7),(7,6),(7,7),(8,1)}
theorem n939 {P : G→Prop} (D : Theory P) : ¬P g939 :=
  lastNode D _ [0,1,2,3,6] [0,2,3] true false (by decide) (by decide) (by decide)
def g940 : G := {(2,7),(3,4),(3,8),(4,3),(4,8),(5,6),(6,5),(6,7),(7,2),(7,5),(8,1)}
theorem n940 {P : G→Prop} (D : Theory P) : ¬P g940 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g941 : G := {(2,7),(3,6),(4,5),(4,8),(5,4),(5,8),(6,3),(7,2),(7,6),(8,0),(8,1)}
theorem n941 {P : G→Prop} (D : Theory P) : ¬P g941 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g942 : G := {(1,6),(2,5),(3,4),(3,8),(4,3),(4,8),(5,2),(6,1),(6,5),(7,7),(8,0)}
theorem n942 {P : G→Prop} (D : Theory P) : ¬P g942 :=
  lastNode D _ [0,1,2,3,7] [1,2,3] true false (by decide) (by decide) (by decide)
def g943 : G := {(1,6),(2,5),(3,4),(3,8),(4,3),(4,8),(5,2),(6,7),(7,5),(7,6),(8,1)}
theorem n943 {P : G→Prop} (D : Theory P) : ¬P g943 :=
  lastNode D _ [0,1,2,3,6] [0,2,3] true false (by decide) (by decide) (by decide)
def g944 : G := {(1,0),(2,7),(3,6),(4,5),(4,8),(5,4),(5,8),(6,3),(7,2),(7,6),(8,1)}
theorem n944 {P : G→Prop} (D : Theory P) : ¬P g944 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g945 : G := {(1,6),(2,5),(3,4),(3,8),(4,3),(4,8),(5,2),(6,7),(7,5),(7,6),(8,0)}
theorem n945 {P : G→Prop} (D : Theory P) : ¬P g945 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g946 : G := {(1,6),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,2),(7,7),(8,0)}
theorem n946 {P : G→Prop} (D : Theory P) : ¬P g946 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g947 : G := {(1,6),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,2),(7,7),(8,1)}
theorem n947 {P : G→Prop} (D : Theory P) : ¬P g947 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g948 : G := {(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,2),(7,7),(8,0),(8,1)}
theorem n948 {P : G→Prop} (D : Theory P) : ¬P g948 :=
  lastNode D _ [0,1,2,3,5] [2,3,5] true false (by decide) (by decide) (by decide)
def g949 : G := {(1,7),(2,3),(3,2),(4,5),(4,8),(5,4),(5,8),(6,6),(7,1),(7,7),(8,0)}
theorem n949 {P : G→Prop} (D : Theory P) : ¬P g949 :=
  lastNode D _ [0,1,2,4,6] [1,2,4] true false (by decide) (by decide) (by decide)
def g950 : G := {(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,2),(7,7),(8,1),(8,6)}
theorem n950 {P : G→Prop} (D : Theory P) : ¬P g950 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g951 : G := {(2,7),(3,6),(4,5),(4,8),(5,4),(5,8),(6,3),(6,5),(7,2),(7,7),(8,1)}
theorem n951 {P : G→Prop} (D : Theory P) : ¬P g951 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g952 : G := {(2,6),(3,7),(4,5),(4,8),(5,4),(5,8),(6,2),(6,6),(7,3),(7,7),(8,1)}
theorem n952 {P : G→Prop} (D : Theory P) : ¬P g952 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g953 : G := {(1,0),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,2),(7,7),(8,1)}
theorem n953 {P : G→Prop} (D : Theory P) : ¬P g953 :=
  lastNode D _ [0,1,2,3,5] [2,3,5] true false (by decide) (by decide) (by decide)
def g954 : G := {(1,7),(2,3),(3,2),(4,5),(5,4),(6,7),(6,8),(7,6),(7,8),(8,0),(8,1)}
theorem n954 {P : G→Prop} (D : Theory P) : ¬P g954 :=
  lastNode D _ [0,1,2,4,6] [2,4,6] true false (by decide) (by decide) (by decide)
def g955 : G := {(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,2),(7,6),(8,0),(8,1)}
theorem n955 {P : G→Prop} (D : Theory P) : ¬P g955 :=
  lastNode D _ [0,1,2,3,5] [2,3,5] true false (by decide) (by decide) (by decide)
def g956 : G := {(0,6),(1,2),(2,1),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,7),(8,0)}
theorem n956 {P : G→Prop} (D : Theory P) : ¬P g956 :=
  lastNode D _ [0,1,3,5,7] [1,3,5] true false (by decide) (by decide) (by decide)
def g957 : G := {(1,6),(2,3),(3,2),(4,5),(4,8),(5,4),(5,8),(6,1),(6,5),(7,7),(8,0)}
theorem n957 {P : G→Prop} (D : Theory P) : ¬P g957 :=
  lastNode D _ [0,1,2,4,7] [1,2,4] true false (by decide) (by decide) (by decide)
def g958 : G := {(1,6),(2,3),(3,2),(4,5),(4,8),(5,4),(5,8),(6,1),(7,6),(7,7),(8,0)}
theorem n958 {P : G→Prop} (D : Theory P) : ¬P g958 :=
  lastNode D _ [0,1,2,4,7] [1,2,4] true false (by decide) (by decide) (by decide)
def g959 : G := {(1,2),(2,1),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,6),(7,7),(8,0)}
theorem n959 {P : G→Prop} (D : Theory P) : ¬P g959 :=
  lastNode D _ [0,1,3,5,7] [1,3,5] true false (by decide) (by decide) (by decide)
end Cached8101.CutEight.Certificate
