import PEqualNP.Research.L_meta_8101.L_meta_8101_P8EFinite
namespace Cached8101.CutEight.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g816 : G := {(0,6),(1,5),(2,3),(3,2),(4,6),(4,8),(5,1),(6,0),(7,4),(7,5),(8,7)}
theorem n816 {P : G→Prop} (D : Theory P) : ¬P g816 :=
  lastNode D _ [0,1,2,4,7] [0,1,2] true false (by decide) (by decide) (by decide)
def g817 : G := {(0,8),(1,7),(2,5),(3,4),(4,3),(5,2),(6,0),(6,5),(7,0),(7,1),(8,6)}
theorem n817 {P : G→Prop} (D : Theory P) : ¬P g817 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g818 : G := {(0,8),(1,7),(2,5),(3,4),(4,3),(5,2),(6,0),(6,7),(7,1),(7,5),(8,6)}
theorem n818 {P : G→Prop} (D : Theory P) : ¬P g818 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g819 : G := {(0,5),(1,2),(2,1),(3,4),(4,3),(5,0),(6,5),(6,7),(7,7),(7,8),(8,6)}
theorem n819 {P : G→Prop} (D : Theory P) : ¬P g819 :=
  lastNode D _ [0,1,3,6,7] [0,1,3] true false (by decide) (by decide) (by decide)
def g820 : G := {(0,8),(1,6),(2,3),(3,2),(4,5),(5,4),(6,1),(7,0),(7,6),(8,0),(8,7)}
theorem n820 {P : G→Prop} (D : Theory P) : ¬P g820 :=
  lastNode D _ [0,1,2,4,7] [1,2,4] true false (by decide) (by decide) (by decide)
def g821 : G := {(0,6),(0,8),(1,7),(2,3),(3,2),(4,5),(5,4),(6,7),(6,8),(7,1),(8,0)}
theorem n821 {P : G→Prop} (D : Theory P) : ¬P g821 :=
  lastNode D _ [0,1,2,4,6] [1,2,4] true false (by decide) (by decide) (by decide)
def g822 : G := {(0,7),(1,2),(2,1),(3,4),(4,3),(5,6),(6,5),(6,8),(7,0),(7,8),(8,5)}
theorem n822 {P : G→Prop} (D : Theory P) : ¬P g822 :=
  lastNode D _ [0,1,3,5] [0,1,3] false false (by decide) (by decide) (by decide)
def g823 : G := {(0,6),(1,2),(2,1),(3,4),(4,3),(5,7),(5,8),(6,0),(7,5),(7,6),(8,7)}
theorem n823 {P : G→Prop} (D : Theory P) : ¬P g823 :=
  lastNode D _ [0,1,3,5] [0,1,3,5] true false (by decide) (by decide) (by decide)
def g824 : G := {(0,8),(1,0),(2,7),(3,4),(4,3),(5,6),(5,8),(6,5),(7,2),(7,6),(8,1)}
theorem n824 {P : G→Prop} (D : Theory P) : ¬P g824 :=
  lastNode D _ [0,1,2,3,5] [2,3,5] true false (by decide) (by decide) (by decide)
def g825 : G := {(0,8),(1,0),(2,6),(3,4),(4,3),(5,7),(5,8),(6,2),(7,5),(7,6),(8,1)}
theorem n825 {P : G→Prop} (D : Theory P) : ¬P g825 :=
  lastNode D _ [0,1,2,3,5] [2,3,5] true false (by decide) (by decide) (by decide)
def g826 : G := {(0,8),(1,0),(2,7),(3,6),(4,5),(5,4),(5,8),(6,3),(7,2),(7,6),(8,1)}
theorem n826 {P : G→Prop} (D : Theory P) : ¬P g826 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g827 : G := {(0,8),(1,0),(2,3),(3,2),(4,5),(5,4),(6,7),(6,8),(7,6),(7,7),(8,1)}
theorem n827 {P : G→Prop} (D : Theory P) : ¬P g827 :=
  lastNode D _ [0,1,2,4,6] [2,4,6] true false (by decide) (by decide) (by decide)
def g828 : G := {(0,8),(1,0),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(7,7),(8,1)}
theorem n828 {P : G→Prop} (D : Theory P) : ¬P g828 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g829 : G := {(0,8),(1,0),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,8),(8,1),(8,6)}
theorem n829 {P : G→Prop} (D : Theory P) : ¬P g829 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g830 : G := {(0,8),(1,6),(2,5),(3,4),(4,3),(5,2),(5,8),(6,1),(7,0),(7,6),(8,7)}
theorem n830 {P : G→Prop} (D : Theory P) : ¬P g830 :=
  lastNode D _ [0,1,2,3,7] [1,2,3] true false (by decide) (by decide) (by decide)
def g831 : G := {(0,8),(1,2),(2,1),(3,4),(4,3),(5,6),(5,8),(6,5),(7,0),(7,6),(8,7)}
theorem n831 {P : G→Prop} (D : Theory P) : ¬P g831 :=
  lastNode D _ [0,1,3,5,7] [1,3,5] true false (by decide) (by decide) (by decide)
def g832 : G := {(0,8),(1,0),(2,3),(3,2),(4,5),(5,4),(6,7),(7,6),(7,8),(8,1),(8,6)}
theorem n832 {P : G→Prop} (D : Theory P) : ¬P g832 :=
  lastNode D _ [0,1,2,4,6] [1,2,4,6] true true (by decide) (by decide) (by decide)
def g833 : G := {(0,6),(1,6),(2,5),(3,4),(4,3),(5,2),(5,8),(6,1),(7,7),(7,8),(8,0)}
theorem n833 {P : G→Prop} (D : Theory P) : ¬P g833 :=
  lastNode D _ [0,1,2,3,7] [1,2,3] true false (by decide) (by decide) (by decide)
def g834 : G := {(1,6),(2,5),(3,4),(4,3),(5,2),(5,8),(6,1),(6,5),(7,7),(7,8),(8,0)}
theorem n834 {P : G→Prop} (D : Theory P) : ¬P g834 :=
  lastNode D _ [0,1,2,3,7] [1,2,3] true false (by decide) (by decide) (by decide)
def g835 : G := {(0,6),(1,6),(2,3),(3,2),(4,5),(5,4),(6,1),(6,8),(7,7),(7,8),(8,0)}
theorem n835 {P : G→Prop} (D : Theory P) : ¬P g835 :=
  lastNode D _ [0,1,2,4,7] [1,2,4] true false (by decide) (by decide) (by decide)
def g836 : G := {(1,6),(2,5),(3,4),(4,3),(5,2),(6,1),(6,8),(7,7),(7,8),(8,0),(8,5)}
theorem n836 {P : G→Prop} (D : Theory P) : ¬P g836 :=
  lastNode D _ [0,1,2,3,7] [1,2,3] true false (by decide) (by decide) (by decide)
def g837 : G := {(1,6),(2,3),(3,2),(4,5),(5,4),(6,1),(6,8),(7,7),(7,8),(8,0),(8,6)}
theorem n837 {P : G→Prop} (D : Theory P) : ¬P g837 :=
  lastNode D _ [0,1,2,4,7] [1,2,4] true false (by decide) (by decide) (by decide)
def g838 : G := {(1,6),(2,5),(3,4),(4,3),(4,8),(5,2),(6,1),(6,5),(7,7),(7,8),(8,0)}
theorem n838 {P : G→Prop} (D : Theory P) : ¬P g838 :=
  lastNode D _ [0,1,2,3,7] [1,2,3] true false (by decide) (by decide) (by decide)
def g839 : G := {(1,7),(2,5),(3,4),(4,3),(5,2),(5,8),(6,6),(6,8),(7,1),(7,7),(8,0)}
theorem n839 {P : G→Prop} (D : Theory P) : ¬P g839 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g840 : G := {(0,8),(1,5),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(7,6),(8,1)}
theorem n840 {P : G→Prop} (D : Theory P) : ¬P g840 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g841 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(7,6),(8,1)}
theorem n841 {P : G→Prop} (D : Theory P) : ¬P g841 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g842 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(8,1),(8,5)}
theorem n842 {P : G→Prop} (D : Theory P) : ¬P g842 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g843 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(8,1),(8,6)}
theorem n843 {P : G→Prop} (D : Theory P) : ¬P g843 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g844 : G := {(0,8),(1,6),(2,7),(3,6),(4,5),(5,4),(5,8),(6,3),(7,2),(7,7),(8,1)}
theorem n844 {P : G→Prop} (D : Theory P) : ¬P g844 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g845 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(8,0),(8,1)}
theorem n845 {P : G→Prop} (D : Theory P) : ¬P g845 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g846 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(5,8),(6,3),(7,2),(7,6),(8,0),(8,1)}
theorem n846 {P : G→Prop} (D : Theory P) : ¬P g846 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g847 : G := {(1,8),(2,5),(3,4),(4,3),(4,8),(5,2),(6,5),(6,7),(7,6),(7,7),(8,0)}
theorem n847 {P : G→Prop} (D : Theory P) : ¬P g847 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g848 : G := {(1,8),(2,7),(3,4),(4,3),(4,8),(5,6),(6,5),(6,7),(7,2),(7,5),(8,0)}
theorem n848 {P : G→Prop} (D : Theory P) : ¬P g848 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g849 : G := {(1,8),(2,6),(3,5),(4,7),(5,3),(5,8),(6,2),(7,4),(7,6),(8,0),(8,4)}
theorem n849 {P : G→Prop} (D : Theory P) : ¬P g849 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g850 : G := {(0,8),(1,6),(2,5),(3,4),(4,3),(4,8),(5,2),(6,7),(7,5),(7,6),(8,1)}
theorem n850 {P : G→Prop} (D : Theory P) : ¬P g850 :=
  lastNode D _ [0,1,2,3,6] [0,2,3] true false (by decide) (by decide) (by decide)
def g851 : G := {(1,8),(2,5),(3,4),(4,3),(4,8),(5,2),(6,5),(6,7),(7,1),(7,6),(8,0)}
theorem n851 {P : G→Prop} (D : Theory P) : ¬P g851 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g852 : G := {(0,8),(1,6),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(7,7),(8,1)}
theorem n852 {P : G→Prop} (D : Theory P) : ¬P g852 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g853 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(5,8),(6,3),(6,5),(7,2),(7,7),(8,0)}
theorem n853 {P : G→Prop} (D : Theory P) : ¬P g853 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g854 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(7,7),(8,0),(8,5)}
theorem n854 {P : G→Prop} (D : Theory P) : ¬P g854 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g855 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(7,7),(8,0),(8,6)}
theorem n855 {P : G→Prop} (D : Theory P) : ¬P g855 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g856 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(7,7),(8,0),(8,1)}
theorem n856 {P : G→Prop} (D : Theory P) : ¬P g856 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g857 : G := {(1,8),(2,6),(3,7),(4,5),(5,4),(5,8),(6,2),(6,6),(7,3),(7,7),(8,0)}
theorem n857 {P : G→Prop} (D : Theory P) : ¬P g857 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g858 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(7,6),(8,0),(8,1)}
theorem n858 {P : G→Prop} (D : Theory P) : ¬P g858 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g859 : G := {(1,7),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(8,0),(8,1)}
theorem n859 {P : G→Prop} (D : Theory P) : ¬P g859 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g860 : G := {(0,8),(1,7),(2,7),(3,4),(4,3),(5,6),(6,5),(7,2),(7,8),(8,0),(8,1)}
theorem n860 {P : G→Prop} (D : Theory P) : ¬P g860 :=
  lastNode D _ [0,1,2,3,5] [2,3,5] true false (by decide) (by decide) (by decide)
def g861 : G := {(1,7),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,2),(8,0),(8,5)}
theorem n861 {P : G→Prop} (D : Theory P) : ¬P g861 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g862 : G := {(0,8),(1,7),(2,6),(3,4),(4,3),(5,7),(6,2),(6,8),(7,5),(8,1),(8,5)}
theorem n862 {P : G→Prop} (D : Theory P) : ¬P g862 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g863 : G := {(1,8),(2,7),(3,5),(4,6),(5,3),(5,8),(6,4),(7,2),(7,6),(8,0),(8,4)}
theorem n863 {P : G→Prop} (D : Theory P) : ¬P g863 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
end Cached8101.CutEight.Certificate
