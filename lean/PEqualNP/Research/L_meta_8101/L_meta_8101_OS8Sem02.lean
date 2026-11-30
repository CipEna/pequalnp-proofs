import PEqualNP.Research.L_meta_8101.L_meta_8101_OS8Value
namespace Cached8101.OS8Trace
open Restricted Restricted.EightCuts
set_option maxRecDepth 8000
theorem rules6 {c} {m : EightWindow c} (I : EightIndex m) : Input6 (value I) := by
  classical
  exact {
    c863 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 3 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c864 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 3 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c865 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 3 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c867 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 3 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c868 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 3 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c870 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 2 3 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c871 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 3 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c872 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 3 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c874 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 2 3 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c875 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 3 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c877 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 3 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c878 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 3 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c879 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 3 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c880 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 3 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c882 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 3 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c884 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 4 1 (by decide) h0 h1))
    c885 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 4 2 (by decide) h0 h1))
    c886 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 4 3 (by decide) h0 h1))
    c888 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 4 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c891 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 4 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c892 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 4 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c893 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 4 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c894 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 2 4 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c895 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 4 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c896 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 4 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c897 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 4 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c899 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 4 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c900 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 4 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c901 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 4 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c902 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 2 4 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c903 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 4 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c904 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 4 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c905 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 4 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c906 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 2 4 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c907 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 4 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c908 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 4 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c909 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 4 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c911 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 4 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c913 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 4 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c914 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 4 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c915 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 4 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c916 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 4 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c917 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 4 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c918 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 4 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c920 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 5 1 (by decide) h0 h1))
    c921 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 5 2 (by decide) h0 h1))
    c922 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 5 3 (by decide) h0 h1))
    c924 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 5 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c925 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 5 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c927 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 5 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c928 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 5 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c929 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 5 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c931 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 5 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c932 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 5 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c933 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 5 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c935 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 5 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c936 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 5 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c937 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 5 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c938 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 2 5 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c939 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 5 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c940 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 5 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c941 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 5 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c942 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 2 5 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c943 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 5 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c944 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 5 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c945 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 5 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c947 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 5 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c949 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 5 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c950 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 5 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c951 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 5 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c952 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 5 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c953 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 5 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c954 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 5 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c955 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 6 0 (by decide) h0 h1))
    c956 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 6 1 (by decide) h0 h1))
    c957 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 6 2 (by decide) h0 h1))
    c958 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 6 3 (by decide) h0 h1))
    c960 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 6 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c963 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 6 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c964 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 6 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
  }
theorem rules7 {c} {m : EightWindow c} (I : EightIndex m) : Input7 (value I) := by
  classical
  exact {
    c965 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 6 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c967 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 6 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c968 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 6 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c971 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 6 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c972 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 6 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c973 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 6 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c975 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 6 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c976 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 6 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c977 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 6 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c978 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 2 6 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c979 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 6 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c980 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 6 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c981 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 6 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c982 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 2 6 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c983 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 6 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c985 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 6 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c986 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 6 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c987 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 6 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c988 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 6 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c989 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 6 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c990 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 6 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c991 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 7 0 (by decide) h0 h1))
    c992 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 7 1 (by decide) h0 h1))
    c993 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 7 2 (by decide) h0 h1))
    c994 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 2 7 3 (by decide) h0 h1))
    c995 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 7 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c996 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 7 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c997 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 7 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c999 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 7 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1000 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 7 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1003 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 7 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1004 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 7 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1006 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 2 7 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1007 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 7 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1008 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 7 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1009 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 7 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1011 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 7 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1012 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 7 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1013 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 7 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1014 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 2 7 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1015 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 2 7 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1016 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 2 7 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1017 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 2 7 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1018 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 2 7 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1019 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 7 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1021 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 7 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1023 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 7 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1024 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 7 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1025 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 7 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1026 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 2 7 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1027 := cutPPPP (fun h0 h1 h2 h3 => (by
           have e : ∀ w : Fin 4, ¬ back I 3 w := by intro w; fin_cases w <;> assumption
           exact e (I.r 3) ((I.pair 3 _).mpr (.inl rfl))))
    c1028 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {0,1,2} 3 (collect3 0 1 2 h0 h1 h2))) (by decide))
    c1029 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {0,1,3} 3 (collect3 0 1 3 h0 h1 h2))) (by decide))
    c1030 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {0,2,3} 3 (collect3 0 2 3 h0 h1 h2))) (by decide))
    c1031 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {1,2,3} 3 (collect3 1 2 3 h0 h1 h2))) (by decide))
    c1032 := cutPPPP (fun h0 h1 h2 h3 => (by
           have e : ∀ w : Fin 4, ¬ route I 3 w := by intro w; fin_cases w <;> assumption
           exact e (I.r 3) rfl))
    c1034 := cutNN (fun h0 h1 => (by decide : (0 : Fin 4) ≠ 2) (h0.symm.trans h1))
    c1036 := cutNN (fun h0 h1 => (by decide : (1 : Fin 4) ≠ 2) (h0.symm.trans h1))
    c1037 := cutNN (fun h0 h1 => (by decide : (1 : Fin 4) ≠ 3) (h0.symm.trans h1))
    c1038 := cutNN (fun h0 h1 => (by decide : (2 : Fin 4) ≠ 3) (h0.symm.trans h1))
    c1039 := cutNP (fun h0 h1 => h1 ((I.pair 3 0).mpr (.inl h0.symm)))
    c1040 := cutNP (fun h0 h1 => h1 ((I.pair 3 1).mpr (.inl h0.symm)))
    c1041 := cutNP (fun h0 h1 => h1 ((I.pair 3 2).mpr (.inl h0.symm)))
    c1042 := cutNP (fun h0 h1 => h1 ((I.pair 3 3).mpr (.inl h0.symm)))
    c1044 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,1,2,4} 3 (by decide) (collect4 0 1 2 4 h0 h1 h2 h3))) (by decide))
    c1045 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,1,2,5} 3 (by decide) (collect4 0 1 2 5 h0 h1 h2 h3))) (by decide))
    c1046 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,1,2,6} 3 (by decide) (collect4 0 1 2 6 h0 h1 h2 h3))) (by decide))
    c1047 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,1,2,7} 3 (by decide) (collect4 0 1 2 7 h0 h1 h2 h3))) (by decide))
    c1054 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,1,4,7} 3 (by decide) (collect4 0 1 4 7 h0 h1 h2 h3))) (by decide))
    c1056 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,1,5,7} 3 (by decide) (collect4 0 1 5 7 h0 h1 h2 h3))) (by decide))
    c1057 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,1,6,7} 3 (by decide) (collect4 0 1 6 7 h0 h1 h2 h3))) (by decide))
    c1058 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,2,3,4} 3 (by decide) (collect4 0 2 3 4 h0 h1 h2 h3))) (by decide))
    c1062 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,2,4,5} 3 (by decide) (collect4 0 2 4 5 h0 h1 h2 h3))) (by decide))
    c1063 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,2,4,6} 3 (by decide) (collect4 0 2 4 6 h0 h1 h2 h3))) (by decide))
    c1064 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,2,4,7} 3 (by decide) (collect4 0 2 4 7 h0 h1 h2 h3))) (by decide))
    c1065 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,2,5,6} 3 (by decide) (collect4 0 2 5 6 h0 h1 h2 h3))) (by decide))
    c1066 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,2,5,7} 3 (by decide) (collect4 0 2 5 7 h0 h1 h2 h3))) (by decide))
    c1067 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,2,6,7} 3 (by decide) (collect4 0 2 6 7 h0 h1 h2 h3))) (by decide))
    c1068 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,3,4,5} 3 (by decide) (collect4 0 3 4 5 h0 h1 h2 h3))) (by decide))
    c1069 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,3,4,6} 3 (by decide) (collect4 0 3 4 6 h0 h1 h2 h3))) (by decide))
  }
theorem rules8 {c} {m : EightWindow c} (I : EightIndex m) : Input8 (value I) := by
  classical
  exact {
    c1070 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,3,4,7} 3 (by decide) (collect4 0 3 4 7 h0 h1 h2 h3))) (by decide))
    c1072 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,3,5,7} 3 (by decide) (collect4 0 3 5 7 h0 h1 h2 h3))) (by decide))
    c1073 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,3,6,7} 3 (by decide) (collect4 0 3 6 7 h0 h1 h2 h3))) (by decide))
    c1074 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,4,5,6} 3 (by decide) (collect4 0 4 5 6 h0 h1 h2 h3))) (by decide))
    c1075 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,4,5,7} 3 (by decide) (collect4 0 4 5 7 h0 h1 h2 h3))) (by decide))
    c1076 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,4,6,7} 3 (by decide) (collect4 0 4 6 7 h0 h1 h2 h3))) (by decide))
    c1077 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {0,5,6,7} 3 (by decide) (collect4 0 5 6 7 h0 h1 h2 h3))) (by decide))
    c1078 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,2,3,4} 3 (by decide) (collect4 1 2 3 4 h0 h1 h2 h3))) (by decide))
    c1081 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,2,3,7} 3 (by decide) (collect4 1 2 3 7 h0 h1 h2 h3))) (by decide))
    c1082 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,2,4,5} 3 (by decide) (collect4 1 2 4 5 h0 h1 h2 h3))) (by decide))
    c1083 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,2,4,6} 3 (by decide) (collect4 1 2 4 6 h0 h1 h2 h3))) (by decide))
    c1084 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,2,4,7} 3 (by decide) (collect4 1 2 4 7 h0 h1 h2 h3))) (by decide))
    c1085 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,2,5,6} 3 (by decide) (collect4 1 2 5 6 h0 h1 h2 h3))) (by decide))
    c1086 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,2,5,7} 3 (by decide) (collect4 1 2 5 7 h0 h1 h2 h3))) (by decide))
    c1087 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,2,6,7} 3 (by decide) (collect4 1 2 6 7 h0 h1 h2 h3))) (by decide))
    c1088 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,3,4,5} 3 (by decide) (collect4 1 3 4 5 h0 h1 h2 h3))) (by decide))
    c1089 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,3,4,6} 3 (by decide) (collect4 1 3 4 6 h0 h1 h2 h3))) (by decide))
    c1090 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,3,4,7} 3 (by decide) (collect4 1 3 4 7 h0 h1 h2 h3))) (by decide))
    c1091 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,3,5,6} 3 (by decide) (collect4 1 3 5 6 h0 h1 h2 h3))) (by decide))
    c1092 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,3,5,7} 3 (by decide) (collect4 1 3 5 7 h0 h1 h2 h3))) (by decide))
    c1093 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,3,6,7} 3 (by decide) (collect4 1 3 6 7 h0 h1 h2 h3))) (by decide))
    c1094 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,4,5,6} 3 (by decide) (collect4 1 4 5 6 h0 h1 h2 h3))) (by decide))
    c1095 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,4,5,7} 3 (by decide) (collect4 1 4 5 7 h0 h1 h2 h3))) (by decide))
    c1096 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,4,6,7} 3 (by decide) (collect4 1 4 6 7 h0 h1 h2 h3))) (by decide))
    c1097 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {1,5,6,7} 3 (by decide) (collect4 1 5 6 7 h0 h1 h2 h3))) (by decide))
    c1098 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {2,3,4,5} 3 (by decide) (collect4 2 3 4 5 h0 h1 h2 h3))) (by decide))
    c1099 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {2,3,4,6} 3 (by decide) (collect4 2 3 4 6 h0 h1 h2 h3))) (by decide))
    c1100 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {2,3,4,7} 3 (by decide) (collect4 2 3 4 7 h0 h1 h2 h3))) (by decide))
    c1101 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {2,3,5,6} 3 (by decide) (collect4 2 3 5 6 h0 h1 h2 h3))) (by decide))
    c1102 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {2,3,5,7} 3 (by decide) (collect4 2 3 5 7 h0 h1 h2 h3))) (by decide))
    c1103 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {2,3,6,7} 3 (by decide) (collect4 2 3 6 7 h0 h1 h2 h3))) (by decide))
    c1104 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {2,4,5,6} 3 (by decide) (collect4 2 4 5 6 h0 h1 h2 h3))) (by decide))
    c1105 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {2,4,5,7} 3 (by decide) (collect4 2 4 5 7 h0 h1 h2 h3))) (by decide))
    c1106 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {2,4,6,7} 3 (by decide) (collect4 2 4 6 7 h0 h1 h2 h3))) (by decide))
    c1107 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {2,5,6,7} 3 (by decide) (collect4 2 5 6 7 h0 h1 h2 h3))) (by decide))
    c1108 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {3,4,5,6} 3 (by decide) (collect4 3 4 5 6 h0 h1 h2 h3))) (by decide))
    c1109 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {3,4,5,7} 3 (by decide) (collect4 3 4 5 7 h0 h1 h2 h3))) (by decide))
    c1110 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {3,4,6,7} 3 (by decide) (collect4 3 4 6 7 h0 h1 h2 h3))) (by decide))
    c1111 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {3,5,6,7} 3 (by decide) (collect4 3 5 6 7 h0 h1 h2 h3))) (by decide))
    c1112 := cutNNNN (fun h0 h1 h2 h3 => (Nat.not_lt_of_le (threeTagged I {4,5,6,7} 3 (by decide) (collect4 4 5 6 7 h0 h1 h2 h3))) (by decide))
    c1113 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 3 0 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
    c1114 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 3 1 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
    c1115 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 3 2 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
    c1116 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 3 3 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
    c1117 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 3 0 0 (by decide) h0 h1))
    c1118 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 3 0 1 (by decide) h0 h1))
    c1127 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 0 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1129 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 0 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1131 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 0 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1135 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 0 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1139 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 0 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1141 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 0 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1146 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 0 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1148 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 0 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1149 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 0 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1151 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 0 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1154 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 3 1 1 (by decide) h0 h1))
    c1155 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 3 1 2 (by decide) h0 h1))
    c1156 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 3 1 3 (by decide) h0 h1))
    c1162 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 3 1 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1163 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 1 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1167 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 1 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1169 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 1 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1170 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 3 1 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1171 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 1 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1173 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 1 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1174 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 3 1 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1175 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 1 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1176 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 3 1 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1177 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 1 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1178 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 3 1 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1179 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 1 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1180 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 3 1 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1183 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 1 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1184 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 1 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1185 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 1 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1186 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 1 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1187 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 1 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1188 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 1 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1190 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 3 2 1 (by decide) h0 h1))
  }

end Cached8101.OS8Trace
