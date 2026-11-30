import PEqualNP.Research.L_meta_8101.L_meta_8101_OS8Value
namespace Cached8101.OS8Trace
open Restricted Restricted.EightCuts
set_option maxRecDepth 8000
theorem rules15 {c} {m : EightWindow c} (I : EightIndex m) : Input15 (value I) := by
  classical
  exact {
    c1879 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 2 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1880 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 2 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1881 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 3 0 (by decide) h0 h1))
    c1882 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 3 1 (by decide) h0 h1))
    c1883 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 3 2 (by decide) h0 h1))
    c1884 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 3 3 (by decide) h0 h1))
    c1885 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 3 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1886 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 3 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1887 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 3 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1889 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 3 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1890 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 3 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1893 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 3 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1894 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 3 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1897 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 3 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1898 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 3 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1899 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 3 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1900 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 5 3 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1901 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 3 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1902 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 3 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1903 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 3 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1904 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 5 3 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1905 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 3 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1906 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 3 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1907 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 3 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1908 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 5 3 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1909 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 3 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1911 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 3 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1912 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 3 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1913 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 3 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1914 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 3 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1915 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 3 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1916 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 3 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1917 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 4 0 (by decide) h0 h1))
    c1918 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 4 1 (by decide) h0 h1))
    c1919 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 4 2 (by decide) h0 h1))
    c1920 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 4 3 (by decide) h0 h1))
    c1923 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 4 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1924 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 5 4 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1925 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 4 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1927 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 4 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1928 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 5 4 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1929 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 4 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1931 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 4 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1932 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 5 4 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1933 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 4 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1934 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 4 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1935 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 4 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1936 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 5 4 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1937 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 4 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1938 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 4 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1939 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 4 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1940 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 5 4 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1941 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 4 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1942 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 4 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1943 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 4 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1944 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 5 4 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1946 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 4 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1947 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 4 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1948 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 4 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1949 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 4 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1950 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 4 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1951 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 4 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1952 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 4 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1953 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 6 0 (by decide) h0 h1))
    c1954 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 6 1 (by decide) h0 h1))
    c1955 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 6 2 (by decide) h0 h1))
    c1956 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 6 3 (by decide) h0 h1))
    c1957 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 6 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1958 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 6 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1959 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 6 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1961 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 6 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1962 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 6 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1963 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 6 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1965 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 6 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1966 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 6 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1969 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 6 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1970 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 6 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1971 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 6 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1972 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 5 6 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1974 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 6 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
  }
theorem rules16 {c} {m : EightWindow c} (I : EightIndex m) : Input16 (value I) := by
  classical
  exact {
    c1976 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 5 6 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1978 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 6 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1980 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 5 6 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1981 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 6 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1982 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 6 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1983 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 6 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1984 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 6 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1985 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 6 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1986 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 6 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1988 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 6 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1990 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 7 1 (by decide) h0 h1))
    c1991 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 7 2 (by decide) h0 h1))
    c1992 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 5 7 3 (by decide) h0 h1))
    c1993 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 7 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1994 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 7 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1997 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 7 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1998 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 7 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1999 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 7 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2002 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 7 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2005 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 7 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2006 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 7 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2007 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 5 7 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2008 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 5 7 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c2009 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 5 7 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2010 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 7 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2012 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 5 7 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c2014 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 5 7 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2016 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 5 7 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c2017 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 7 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2019 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 7 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2020 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 7 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2021 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 7 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2022 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 7 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2023 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 7 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2024 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 5 7 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2025 := cutPPPP (fun h0 h1 h2 h3 => (by
           have e : ∀ w : Fin 4, ¬ back I 6 w := by intro w; fin_cases w <;> assumption
           exact e (I.r 6) ((I.pair 6 _).mpr (.inl rfl))))
    c2026 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {0,1,2} 6 (collect3 0 1 2 h0 h1 h2))) (by decide))
    c2027 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {0,1,3} 6 (collect3 0 1 3 h0 h1 h2))) (by decide))
    c2028 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {0,2,3} 6 (collect3 0 2 3 h0 h1 h2))) (by decide))
    c2029 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {1,2,3} 6 (collect3 1 2 3 h0 h1 h2))) (by decide))
    c2030 := cutPPPP (fun h0 h1 h2 h3 => (by
           have e : ∀ w : Fin 4, ¬ route I 6 w := by intro w; fin_cases w <;> assumption
           exact e (I.r 6) rfl))
    c2034 := cutNN (fun h0 h1 => (by decide : (1 : Fin 4) ≠ 2) (h0.symm.trans h1))
    c2035 := cutNN (fun h0 h1 => (by decide : (1 : Fin 4) ≠ 3) (h0.symm.trans h1))
    c2036 := cutNN (fun h0 h1 => (by decide : (2 : Fin 4) ≠ 3) (h0.symm.trans h1))
    c2037 := cutNP (fun h0 h1 => h1 ((I.pair 6 0).mpr (.inl h0.symm)))
    c2038 := cutNP (fun h0 h1 => h1 ((I.pair 6 1).mpr (.inl h0.symm)))
    c2039 := cutNP (fun h0 h1 => h1 ((I.pair 6 2).mpr (.inl h0.symm)))
    c2040 := cutNP (fun h0 h1 => h1 ((I.pair 6 3).mpr (.inl h0.symm)))
    c2041 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,3,4} (v := m.target (I.x 6)) (collect5 0 1 2 3 4 h0 h1 h2 h3 h4))) (by decide))
    c2042 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,3,5} (v := m.target (I.x 6)) (collect5 0 1 2 3 5 h0 h1 h2 h3 h4))) (by decide))
    c2043 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,3,6} (v := m.target (I.x 6)) (collect5 0 1 2 3 6 h0 h1 h2 h3 h4))) (by decide))
    c2044 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,3,7} (v := m.target (I.x 6)) (collect5 0 1 2 3 7 h0 h1 h2 h3 h4))) (by decide))
    c2047 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,4,7} (v := m.target (I.x 6)) (collect5 0 1 2 4 7 h0 h1 h2 h3 h4))) (by decide))
    c2048 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,5,6} (v := m.target (I.x 6)) (collect5 0 1 2 5 6 h0 h1 h2 h3 h4))) (by decide))
    c2049 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,5,7} (v := m.target (I.x 6)) (collect5 0 1 2 5 7 h0 h1 h2 h3 h4))) (by decide))
    c2050 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,6,7} (v := m.target (I.x 6)) (collect5 0 1 2 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2051 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,3,4,5} (v := m.target (I.x 6)) (collect5 0 1 3 4 5 h0 h1 h2 h3 h4))) (by decide))
    c2053 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,3,4,7} (v := m.target (I.x 6)) (collect5 0 1 3 4 7 h0 h1 h2 h3 h4))) (by decide))
    c2054 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,3,5,6} (v := m.target (I.x 6)) (collect5 0 1 3 5 6 h0 h1 h2 h3 h4))) (by decide))
    c2055 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,3,5,7} (v := m.target (I.x 6)) (collect5 0 1 3 5 7 h0 h1 h2 h3 h4))) (by decide))
    c2056 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,3,6,7} (v := m.target (I.x 6)) (collect5 0 1 3 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2057 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,4,5,6} (v := m.target (I.x 6)) (collect5 0 1 4 5 6 h0 h1 h2 h3 h4))) (by decide))
    c2058 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,4,5,7} (v := m.target (I.x 6)) (collect5 0 1 4 5 7 h0 h1 h2 h3 h4))) (by decide))
    c2059 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,4,6,7} (v := m.target (I.x 6)) (collect5 0 1 4 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2060 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,5,6,7} (v := m.target (I.x 6)) (collect5 0 1 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2061 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,3,4,5} (v := m.target (I.x 6)) (collect5 0 2 3 4 5 h0 h1 h2 h3 h4))) (by decide))
    c2062 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,3,4,6} (v := m.target (I.x 6)) (collect5 0 2 3 4 6 h0 h1 h2 h3 h4))) (by decide))
    c2063 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,3,4,7} (v := m.target (I.x 6)) (collect5 0 2 3 4 7 h0 h1 h2 h3 h4))) (by decide))
    c2064 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,3,5,6} (v := m.target (I.x 6)) (collect5 0 2 3 5 6 h0 h1 h2 h3 h4))) (by decide))
    c2065 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,3,5,7} (v := m.target (I.x 6)) (collect5 0 2 3 5 7 h0 h1 h2 h3 h4))) (by decide))
    c2066 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,3,6,7} (v := m.target (I.x 6)) (collect5 0 2 3 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2067 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,4,5,6} (v := m.target (I.x 6)) (collect5 0 2 4 5 6 h0 h1 h2 h3 h4))) (by decide))
    c2068 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,4,5,7} (v := m.target (I.x 6)) (collect5 0 2 4 5 7 h0 h1 h2 h3 h4))) (by decide))
    c2069 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,4,6,7} (v := m.target (I.x 6)) (collect5 0 2 4 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2070 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,5,6,7} (v := m.target (I.x 6)) (collect5 0 2 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2071 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,3,4,5,6} (v := m.target (I.x 6)) (collect5 0 3 4 5 6 h0 h1 h2 h3 h4))) (by decide))
    c2072 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,3,4,5,7} (v := m.target (I.x 6)) (collect5 0 3 4 5 7 h0 h1 h2 h3 h4))) (by decide))
    c2073 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,3,4,6,7} (v := m.target (I.x 6)) (collect5 0 3 4 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2074 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,3,5,6,7} (v := m.target (I.x 6)) (collect5 0 3 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2075 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,4,5,6,7} (v := m.target (I.x 6)) (collect5 0 4 5 6 7 h0 h1 h2 h3 h4))) (by decide))
  }
theorem rules17 {c} {m : EightWindow c} (I : EightIndex m) : Input17 (value I) := by
  classical
  exact {
    c2076 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,3,4,5} (v := m.target (I.x 6)) (collect5 1 2 3 4 5 h0 h1 h2 h3 h4))) (by decide))
    c2077 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,3,4,6} (v := m.target (I.x 6)) (collect5 1 2 3 4 6 h0 h1 h2 h3 h4))) (by decide))
    c2078 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,3,4,7} (v := m.target (I.x 6)) (collect5 1 2 3 4 7 h0 h1 h2 h3 h4))) (by decide))
    c2079 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,3,5,6} (v := m.target (I.x 6)) (collect5 1 2 3 5 6 h0 h1 h2 h3 h4))) (by decide))
    c2080 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,3,5,7} (v := m.target (I.x 6)) (collect5 1 2 3 5 7 h0 h1 h2 h3 h4))) (by decide))
    c2081 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,3,6,7} (v := m.target (I.x 6)) (collect5 1 2 3 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2082 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,4,5,6} (v := m.target (I.x 6)) (collect5 1 2 4 5 6 h0 h1 h2 h3 h4))) (by decide))
    c2083 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,4,5,7} (v := m.target (I.x 6)) (collect5 1 2 4 5 7 h0 h1 h2 h3 h4))) (by decide))
    c2084 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,4,6,7} (v := m.target (I.x 6)) (collect5 1 2 4 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2085 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,5,6,7} (v := m.target (I.x 6)) (collect5 1 2 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2086 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,3,4,5,6} (v := m.target (I.x 6)) (collect5 1 3 4 5 6 h0 h1 h2 h3 h4))) (by decide))
    c2087 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,3,4,5,7} (v := m.target (I.x 6)) (collect5 1 3 4 5 7 h0 h1 h2 h3 h4))) (by decide))
    c2088 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,3,4,6,7} (v := m.target (I.x 6)) (collect5 1 3 4 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2089 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,3,5,6,7} (v := m.target (I.x 6)) (collect5 1 3 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2090 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,4,5,6,7} (v := m.target (I.x 6)) (collect5 1 4 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2091 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {2,3,4,5,6} (v := m.target (I.x 6)) (collect5 2 3 4 5 6 h0 h1 h2 h3 h4))) (by decide))
    c2092 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {2,3,4,5,7} (v := m.target (I.x 6)) (collect5 2 3 4 5 7 h0 h1 h2 h3 h4))) (by decide))
    c2093 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {2,3,4,6,7} (v := m.target (I.x 6)) (collect5 2 3 4 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2094 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {2,3,5,6,7} (v := m.target (I.x 6)) (collect5 2 3 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2095 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {2,4,5,6,7} (v := m.target (I.x 6)) (collect5 2 4 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2096 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {3,4,5,6,7} (v := m.target (I.x 6)) (collect5 3 4 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2097 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 6 0 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
    c2098 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 6 1 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
    c2099 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 6 2 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
    c2100 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 6 3 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
    c2101 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 6 0 0 (by decide) h0 h1))
    c2102 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 6 0 1 (by decide) h0 h1))
    c2108 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 6 0 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c2109 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 0 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2111 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 0 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2113 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 0 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2115 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 0 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2117 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 0 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2119 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 0 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2123 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 0 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2125 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 0 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2130 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 0 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2132 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 0 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2133 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 0 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2135 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 0 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2138 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 6 1 1 (by decide) h0 h1))
    c2139 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 6 1 2 (by decide) h0 h1))
    c2140 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 6 1 3 (by decide) h0 h1))
    c2145 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 1 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2147 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 1 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2149 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 1 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2151 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 1 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2153 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 1 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2154 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 6 1 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2155 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 1 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2156 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 6 1 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c2157 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 1 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2158 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 6 1 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2159 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 1 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2160 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 6 1 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c2161 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 1 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2162 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 6 1 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2163 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 1 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2167 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 1 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2168 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 1 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2169 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 1 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2170 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 1 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2171 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 1 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2172 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 1 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2174 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 6 2 1 (by decide) h0 h1))
    c2175 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 6 2 2 (by decide) h0 h1))
    c2176 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 6 2 3 (by decide) h0 h1))
    c2177 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 2 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2179 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 2 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2181 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 2 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2183 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 2 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2187 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 2 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2189 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 2 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2190 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 6 2 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2191 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 2 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2193 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 2 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2194 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 6 2 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2195 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 2 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2196 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 6 2 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c2197 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 2 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
  }

end Cached8101.OS8Trace
