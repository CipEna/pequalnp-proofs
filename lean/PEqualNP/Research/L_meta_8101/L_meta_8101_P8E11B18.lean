import PEqualNP.Research.L_meta_8101.L_meta_8101_P8EFinite
namespace Cached8101.CutEight.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g864 : G := {(1,8),(2,6),(3,4),(4,3),(5,7),(6,2),(6,8),(7,1),(7,5),(8,0),(8,5)}
theorem n864 {P : G→Prop} (D : Theory P) : ¬P g864 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g865 : G := {(1,7),(1,8),(2,6),(3,4),(4,3),(5,7),(6,2),(6,8),(7,5),(8,0),(8,5)}
theorem n865 {P : G→Prop} (D : Theory P) : ¬P g865 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g866 : G := {(1,8),(2,6),(3,4),(4,3),(5,7),(6,2),(6,8),(7,5),(7,7),(8,0),(8,5)}
theorem n866 {P : G→Prop} (D : Theory P) : ¬P g866 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g867 : G := {(0,8),(2,5),(3,4),(4,3),(4,8),(5,2),(6,5),(6,7),(7,1),(7,6),(8,0)}
theorem n867 {P : G→Prop} (D : Theory P) : ¬P g867 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g868 : G := {(1,8),(2,5),(3,4),(4,3),(4,8),(5,2),(6,5),(6,7),(7,6),(7,7),(8,1)}
theorem n868 {P : G→Prop} (D : Theory P) : ¬P g868 :=
  lastNode D _ [0,1,2,3,6] [0,2,3] true false (by decide) (by decide) (by decide)
def g869 : G := {(1,8),(2,7),(3,4),(4,3),(4,8),(5,6),(6,5),(6,7),(7,2),(7,5),(8,1)}
theorem n869 {P : G→Prop} (D : Theory P) : ¬P g869 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g870 : G := {(0,8),(1,6),(2,5),(3,4),(4,3),(4,8),(5,2),(6,1),(6,5),(7,7),(8,0)}
theorem n870 {P : G→Prop} (D : Theory P) : ¬P g870 :=
  lastNode D _ [0,1,2,3,7] [1,2,3] true false (by decide) (by decide) (by decide)
def g871 : G := {(1,8),(2,6),(3,5),(4,7),(5,3),(5,8),(6,2),(7,4),(7,6),(8,1),(8,4)}
theorem n871 {P : G→Prop} (D : Theory P) : ¬P g871 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g872 : G := {(1,0),(1,8),(2,7),(3,6),(4,5),(5,4),(5,8),(6,3),(7,2),(7,6),(8,1)}
theorem n872 {P : G→Prop} (D : Theory P) : ¬P g872 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g873 : G := {(0,8),(1,6),(2,5),(3,4),(4,3),(4,8),(5,2),(6,7),(7,5),(7,6),(8,0)}
theorem n873 {P : G→Prop} (D : Theory P) : ¬P g873 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g874 : G := {(0,8),(1,5),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(7,6),(8,0)}
theorem n874 {P : G→Prop} (D : Theory P) : ¬P g874 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g875 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(7,6),(8,0)}
theorem n875 {P : G→Prop} (D : Theory P) : ¬P g875 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g876 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(8,0),(8,5)}
theorem n876 {P : G→Prop} (D : Theory P) : ¬P g876 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g877 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(8,0),(8,6)}
theorem n877 {P : G→Prop} (D : Theory P) : ¬P g877 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g878 : G := {(0,8),(1,6),(2,7),(3,6),(4,5),(5,4),(5,8),(6,3),(7,2),(7,7),(8,0)}
theorem n878 {P : G→Prop} (D : Theory P) : ¬P g878 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g879 : G := {(0,8),(1,6),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(7,7),(8,0)}
theorem n879 {P : G→Prop} (D : Theory P) : ¬P g879 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g880 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(5,8),(6,3),(6,5),(7,2),(7,7),(8,1)}
theorem n880 {P : G→Prop} (D : Theory P) : ¬P g880 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g881 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(7,7),(8,1),(8,5)}
theorem n881 {P : G→Prop} (D : Theory P) : ¬P g881 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g882 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(7,7),(8,1),(8,6)}
theorem n882 {P : G→Prop} (D : Theory P) : ¬P g882 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g883 : G := {(0,8),(1,7),(2,5),(3,4),(4,3),(5,2),(5,8),(6,6),(7,1),(7,7),(8,0)}
theorem n883 {P : G→Prop} (D : Theory P) : ¬P g883 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g884 : G := {(1,8),(2,6),(3,7),(4,5),(5,4),(5,8),(6,2),(6,6),(7,3),(7,7),(8,1)}
theorem n884 {P : G→Prop} (D : Theory P) : ¬P g884 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g885 : G := {(1,0),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(7,7),(8,1)}
theorem n885 {P : G→Prop} (D : Theory P) : ¬P g885 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g886 : G := {(1,7),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(8,1),(8,5)}
theorem n886 {P : G→Prop} (D : Theory P) : ¬P g886 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g887 : G := {(0,8),(2,6),(3,4),(4,3),(5,7),(6,2),(6,8),(7,1),(7,5),(8,0),(8,5)}
theorem n887 {P : G→Prop} (D : Theory P) : ¬P g887 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g888 : G := {(1,8),(2,7),(3,5),(4,6),(5,3),(5,8),(6,4),(7,2),(7,6),(8,1),(8,4)}
theorem n888 {P : G→Prop} (D : Theory P) : ¬P g888 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g889 : G := {(0,8),(1,7),(2,6),(3,4),(4,3),(5,7),(6,2),(6,8),(7,5),(8,0),(8,5)}
theorem n889 {P : G→Prop} (D : Theory P) : ¬P g889 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g890 : G := {(1,7),(1,8),(2,6),(3,4),(4,3),(5,7),(6,2),(6,8),(7,5),(8,1),(8,5)}
theorem n890 {P : G→Prop} (D : Theory P) : ¬P g890 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g891 : G := {(0,8),(1,6),(2,5),(3,4),(4,3),(5,2),(6,1),(6,8),(7,7),(8,0),(8,5)}
theorem n891 {P : G→Prop} (D : Theory P) : ¬P g891 :=
  lastNode D _ [0,1,2,3,7] [1,2,3] true false (by decide) (by decide) (by decide)
def g892 : G := {(1,8),(2,6),(3,4),(4,3),(5,7),(6,2),(6,8),(7,5),(7,7),(8,1),(8,5)}
theorem n892 {P : G→Prop} (D : Theory P) : ¬P g892 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g893 : G := {(1,0),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,8),(8,1),(8,6)}
theorem n893 {P : G→Prop} (D : Theory P) : ¬P g893 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g894 : G := {(0,8),(1,6),(2,5),(3,4),(4,3),(5,2),(5,8),(6,1),(6,5),(7,7),(8,0)}
theorem n894 {P : G→Prop} (D : Theory P) : ¬P g894 :=
  lastNode D _ [0,1,2,3,7] [1,2,3] true false (by decide) (by decide) (by decide)
def g895 : G := {(0,8),(1,6),(2,3),(3,2),(4,5),(5,4),(6,1),(6,8),(7,6),(7,7),(8,0)}
theorem n895 {P : G→Prop} (D : Theory P) : ¬P g895 :=
  lastNode D _ [0,1,2,4,7] [1,2,4] true false (by decide) (by decide) (by decide)
def g896 : G := {(0,8),(1,6),(2,3),(3,2),(4,5),(5,4),(6,1),(6,8),(7,7),(8,0),(8,6)}
theorem n896 {P : G→Prop} (D : Theory P) : ¬P g896 :=
  lastNode D _ [0,1,2,4,7] [1,2,4] true false (by decide) (by decide) (by decide)
def g897 : G := {(0,8),(1,6),(2,5),(3,4),(4,3),(5,2),(5,8),(6,1),(7,6),(7,7),(8,0)}
theorem n897 {P : G→Prop} (D : Theory P) : ¬P g897 :=
  lastNode D _ [0,1,2,3,7] [1,2,3] true false (by decide) (by decide) (by decide)
def g898 : G := {(1,0),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(7,6),(8,1)}
theorem n898 {P : G→Prop} (D : Theory P) : ¬P g898 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g899 : G := {(1,7),(2,5),(3,4),(4,3),(5,2),(5,8),(6,0),(6,8),(7,1),(7,6),(8,6)}
theorem n899 {P : G→Prop} (D : Theory P) : ¬P g899 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g900 : G := {(0,4),(1,7),(2,3),(3,2),(4,7),(5,6),(5,8),(6,5),(6,8),(7,1),(8,0)}
theorem n900 {P : G→Prop} (D : Theory P) : ¬P g900 :=
  lastNode D _ [0,1,2,4,5] [1,2,5] true false (by decide) (by decide) (by decide)
def g901 : G := {(1,7),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,2),(8,0),(8,1)}
theorem n901 {P : G→Prop} (D : Theory P) : ¬P g901 :=
  lastNode D _ [0,1,2,3,5] [2,3,5] true false (by decide) (by decide) (by decide)
def g902 : G := {(0,7),(1,6),(2,7),(3,6),(4,5),(4,8),(5,4),(5,8),(6,3),(7,2),(8,1)}
theorem n902 {P : G→Prop} (D : Theory P) : ¬P g902 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g903 : G := {(1,7),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,2),(8,0),(8,4)}
theorem n903 {P : G→Prop} (D : Theory P) : ¬P g903 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g904 : G := {(0,6),(1,7),(2,6),(3,4),(4,3),(5,7),(5,8),(6,2),(7,5),(7,8),(8,1)}
theorem n904 {P : G→Prop} (D : Theory P) : ¬P g904 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g905 : G := {(1,7),(2,6),(3,6),(4,5),(4,8),(5,4),(5,8),(6,3),(7,1),(7,2),(8,0)}
theorem n905 {P : G→Prop} (D : Theory P) : ¬P g905 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g906 : G := {(1,7),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,2),(7,6),(8,0)}
theorem n906 {P : G→Prop} (D : Theory P) : ¬P g906 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g907 : G := {(1,7),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(6,8),(7,2),(8,0),(8,6)}
theorem n907 {P : G→Prop} (D : Theory P) : ¬P g907 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g908 : G := {(1,5),(2,7),(3,5),(4,6),(4,8),(5,3),(6,4),(6,8),(7,2),(7,6),(8,0)}
theorem n908 {P : G→Prop} (D : Theory P) : ¬P g908 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g909 : G := {(1,7),(2,7),(3,6),(4,5),(4,8),(5,4),(5,8),(6,3),(7,2),(7,6),(8,0)}
theorem n909 {P : G→Prop} (D : Theory P) : ¬P g909 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g910 : G := {(1,6),(2,7),(3,6),(4,5),(4,8),(5,4),(5,8),(6,3),(7,2),(7,7),(8,0)}
theorem n910 {P : G→Prop} (D : Theory P) : ¬P g910 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g911 : G := {(1,6),(2,7),(3,6),(4,5),(4,8),(5,4),(5,8),(6,3),(7,0),(7,2),(8,1)}
theorem n911 {P : G→Prop} (D : Theory P) : ¬P g911 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
end Cached8101.CutEight.Certificate
