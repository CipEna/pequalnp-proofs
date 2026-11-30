import PEqualNP.Research.L_meta_8101.L_meta_8101_P7FourDiagram
import PEqualNP.Research.L_meta_8101.L_meta_8101_FW71TraceInput
namespace Cached8101.FW71Trace
open FullSix
variable {single : Bool}
set_option maxRecDepth 12000
set_option linter.unusedVariables false
def value (D : Diagram 0 true) (n : Nat) : Prop :=
  if n < 267 then
    if n < 134 then
      if n < 67 then
        if n < 34 then
          if n < 17 then
            if n < 9 then
              if n < 5 then
                if n < 3 then
                  if n < 2 then
                    if n = 1 then 0∈D.adj 0 else False
                  else
                    if n = 2 then 1∈D.adj 0 else False
                else
                  if n < 4 then
                    if n = 3 then 2∈D.adj 0 else False
                  else
                    if n = 4 then 3∈D.adj 0 else False
              else
                if n < 7 then
                  if n < 6 then
                    if n = 5 then 4∈D.adj 0 else False
                  else
                    if n = 6 then 5∈D.adj 0 else False
                else
                  if n < 8 then
                    if n = 7 then 6∈D.adj 0 else False
                  else
                    if n = 8 then 7∈D.adj 0 else False
            else
              if n < 13 then
                if n < 11 then
                  if n < 10 then
                    if n = 9 then 0∈D.adj 1 else False
                  else
                    if n = 10 then 1∈D.adj 1 else False
                else
                  if n < 12 then
                    if n = 11 then 2∈D.adj 1 else False
                  else
                    if n = 12 then 3∈D.adj 1 else False
              else
                if n < 15 then
                  if n < 14 then
                    if n = 13 then 4∈D.adj 1 else False
                  else
                    if n = 14 then 5∈D.adj 1 else False
                else
                  if n < 16 then
                    if n = 15 then 6∈D.adj 1 else False
                  else
                    if n = 16 then 7∈D.adj 1 else False
          else
            if n < 25 then
              if n < 21 then
                if n < 19 then
                  if n < 18 then
                    if n = 17 then 0∈D.adj 2 else False
                  else
                    if n = 18 then 1∈D.adj 2 else False
                else
                  if n < 20 then
                    if n = 19 then 2∈D.adj 2 else False
                  else
                    if n = 20 then 3∈D.adj 2 else False
              else
                if n < 23 then
                  if n < 22 then
                    if n = 21 then 4∈D.adj 2 else False
                  else
                    if n = 22 then 5∈D.adj 2 else False
                else
                  if n < 24 then
                    if n = 23 then 6∈D.adj 2 else False
                  else
                    if n = 24 then 7∈D.adj 2 else False
            else
              if n < 29 then
                if n < 27 then
                  if n < 26 then
                    if n = 25 then 0∈D.adj 3 else False
                  else
                    if n = 26 then 1∈D.adj 3 else False
                else
                  if n < 28 then
                    if n = 27 then 2∈D.adj 3 else False
                  else
                    if n = 28 then 3∈D.adj 3 else False
              else
                if n < 31 then
                  if n < 30 then
                    if n = 29 then 4∈D.adj 3 else False
                  else
                    if n = 30 then 5∈D.adj 3 else False
                else
                  if n < 32 then
                    if n = 31 then 6∈D.adj 3 else False
                  else
                    if n < 33 then
                      if n = 32 then 7∈D.adj 3 else False
                    else
                      if n = 33 then 0∈D.adj 4 else False
        else
          if n < 50 then
            if n < 42 then
              if n < 38 then
                if n < 36 then
                  if n < 35 then
                    if n = 34 then 1∈D.adj 4 else False
                  else
                    if n = 35 then 2∈D.adj 4 else False
                else
                  if n < 37 then
                    if n = 36 then 3∈D.adj 4 else False
                  else
                    if n = 37 then 4∈D.adj 4 else False
              else
                if n < 40 then
                  if n < 39 then
                    if n = 38 then 5∈D.adj 4 else False
                  else
                    if n = 39 then 6∈D.adj 4 else False
                else
                  if n < 41 then
                    if n = 40 then 7∈D.adj 4 else False
                  else
                    if n = 41 then 0∈D.adj 5 else False
            else
              if n < 46 then
                if n < 44 then
                  if n < 43 then
                    if n = 42 then 1∈D.adj 5 else False
                  else
                    if n = 43 then 2∈D.adj 5 else False
                else
                  if n < 45 then
                    if n = 44 then 3∈D.adj 5 else False
                  else
                    if n = 45 then 4∈D.adj 5 else False
              else
                if n < 48 then
                  if n < 47 then
                    if n = 46 then 5∈D.adj 5 else False
                  else
                    if n = 47 then 6∈D.adj 5 else False
                else
                  if n < 49 then
                    if n = 48 then 7∈D.adj 5 else False
                  else
                    if n = 49 then 0∈D.adj 6 else False
          else
            if n < 58 then
              if n < 54 then
                if n < 52 then
                  if n < 51 then
                    if n = 50 then 1∈D.adj 6 else False
                  else
                    if n = 51 then 2∈D.adj 6 else False
                else
                  if n < 53 then
                    if n = 52 then 3∈D.adj 6 else False
                  else
                    if n = 53 then 4∈D.adj 6 else False
              else
                if n < 56 then
                  if n < 55 then
                    if n = 54 then 5∈D.adj 6 else False
                  else
                    if n = 55 then 6∈D.adj 6 else False
                else
                  if n < 57 then
                    if n = 56 then 7∈D.adj 6 else False
                  else
                    if n = 57 then 0∈D.adj 7 else False
            else
              if n < 62 then
                if n < 60 then
                  if n < 59 then
                    if n = 58 then 1∈D.adj 7 else False
                  else
                    if n = 59 then 2∈D.adj 7 else False
                else
                  if n < 61 then
                    if n = 60 then 3∈D.adj 7 else False
                  else
                    if n = 61 then 4∈D.adj 7 else False
              else
                if n < 64 then
                  if n < 63 then
                    if n = 62 then 5∈D.adj 7 else False
                  else
                    if n = 63 then 6∈D.adj 7 else False
                else
                  if n < 65 then
                    if n = 64 then 7∈D.adj 7 else False
                  else
                    if n < 66 then
                      if n = 65 then 0∈D.adj 8 else False
                    else
                      if n = 66 then 1∈D.adj 8 else False
      else
        if n < 100 then
          if n < 83 then
            if n < 75 then
              if n < 71 then
                if n < 69 then
                  if n < 68 then
                    if n = 67 then 2∈D.adj 8 else False
                  else
                    if n = 68 then 3∈D.adj 8 else False
                else
                  if n < 70 then
                    if n = 69 then 4∈D.adj 8 else False
                  else
                    if n = 70 then 5∈D.adj 8 else False
              else
                if n < 73 then
                  if n < 72 then
                    if n = 71 then 6∈D.adj 8 else False
                  else
                    if n = 72 then 7∈D.adj 8 else False
                else
                  if n < 74 then
                    if n = 73 then 0∈D.adj 9 else False
                  else
                    if n = 74 then 1∈D.adj 9 else False
            else
              if n < 79 then
                if n < 77 then
                  if n < 76 then
                    if n = 75 then 2∈D.adj 9 else False
                  else
                    if n = 76 then 3∈D.adj 9 else False
                else
                  if n < 78 then
                    if n = 77 then 4∈D.adj 9 else False
                  else
                    if n = 78 then 5∈D.adj 9 else False
              else
                if n < 81 then
                  if n < 80 then
                    if n = 79 then 6∈D.adj 9 else False
                  else
                    if n = 80 then 7∈D.adj 9 else False
                else
                  if n < 82 then
                    if n = 81 then 0∈D.miss 4 else False
                  else
                    if n = 82 then 1∈D.miss 4 else False
          else
            if n < 91 then
              if n < 87 then
                if n < 85 then
                  if n < 84 then
                    if n = 83 then 2∈D.miss 4 else False
                  else
                    if n = 84 then 3∈D.miss 4 else False
                else
                  if n < 86 then
                    if n = 85 then 4∈D.miss 4 else False
                  else
                    if n = 86 then 5∈D.miss 4 else False
              else
                if n < 89 then
                  if n < 88 then
                    if n = 87 then 6∈D.miss 4 else False
                  else
                    if n = 88 then 7∈D.miss 4 else False
                else
                  if n < 90 then
                    if n = 89 then 0∈D.miss 5 else False
                  else
                    if n = 90 then 1∈D.miss 5 else False
            else
              if n < 95 then
                if n < 93 then
                  if n < 92 then
                    if n = 91 then 2∈D.miss 5 else False
                  else
                    if n = 92 then 3∈D.miss 5 else False
                else
                  if n < 94 then
                    if n = 93 then 4∈D.miss 5 else False
                  else
                    if n = 94 then 5∈D.miss 5 else False
              else
                if n < 97 then
                  if n < 96 then
                    if n = 95 then 6∈D.miss 5 else False
                  else
                    if n = 96 then 7∈D.miss 5 else False
                else
                  if n < 98 then
                    if n = 97 then 0∈D.hold 0 else False
                  else
                    if n < 99 then
                      if n = 98 then 0∈D.hold 1 else False
                    else
                      if n = 99 then 0∈D.hold 2 else False
        else
          if n < 117 then
            if n < 108 then
              if n < 104 then
                if n < 102 then
                  if n < 101 then
                    if n = 100 then 0∈D.hold 3 else False
                  else
                    if n = 101 then 0∈D.hold 4 else False
                else
                  if n < 103 then
                    if n = 102 then 0∈D.hold 5 else False
                  else
                    if n = 103 then FullSix.route D 0 0 else False
              else
                if n < 106 then
                  if n < 105 then
                    if n = 104 then 1∈D.hold 0 else False
                  else
                    if n = 105 then 2∈D.hold 0 else False
                else
                  if n < 107 then
                    if n = 106 then 3∈D.hold 0 else False
                  else
                    if n = 107 then 4∈D.hold 0 else False
            else
              if n < 112 then
                if n < 110 then
                  if n < 109 then
                    if n = 108 then 5∈D.hold 0 else False
                  else
                    if n = 109 then 6∈D.hold 0 else False
                else
                  if n < 111 then
                    if n = 110 then 7∈D.hold 0 else False
                  else
                    if n = 111 then FullSix.route D 0 1 else False
              else
                if n < 114 then
                  if n < 113 then
                    if n = 112 then 1∈D.hold 1 else False
                  else
                    if n = 113 then 2∈D.hold 1 else False
                else
                  if n < 115 then
                    if n = 114 then 3∈D.hold 1 else False
                  else
                    if n < 116 then
                      if n = 115 then 4∈D.hold 1 else False
                    else
                      if n = 116 then 5∈D.hold 1 else False
          else
            if n < 125 then
              if n < 121 then
                if n < 119 then
                  if n < 118 then
                    if n = 117 then 6∈D.hold 1 else False
                  else
                    if n = 118 then 7∈D.hold 1 else False
                else
                  if n < 120 then
                    if n = 119 then FullSix.route D 0 2 else False
                  else
                    if n = 120 then 1∈D.hold 2 else False
              else
                if n < 123 then
                  if n < 122 then
                    if n = 121 then 2∈D.hold 2 else False
                  else
                    if n = 122 then 3∈D.hold 2 else False
                else
                  if n < 124 then
                    if n = 123 then 4∈D.hold 2 else False
                  else
                    if n = 124 then 5∈D.hold 2 else False
            else
              if n < 129 then
                if n < 127 then
                  if n < 126 then
                    if n = 125 then 6∈D.hold 2 else False
                  else
                    if n = 126 then 7∈D.hold 2 else False
                else
                  if n < 128 then
                    if n = 127 then FullSix.route D 0 3 else False
                  else
                    if n = 128 then 1∈D.hold 3 else False
              else
                if n < 131 then
                  if n < 130 then
                    if n = 129 then 2∈D.hold 3 else False
                  else
                    if n = 130 then 3∈D.hold 3 else False
                else
                  if n < 132 then
                    if n = 131 then 4∈D.hold 3 else False
                  else
                    if n < 133 then
                      if n = 132 then 5∈D.hold 3 else False
                    else
                      if n = 133 then 6∈D.hold 3 else False
    else
      if n < 200 then
        if n < 167 then
          if n < 150 then
            if n < 142 then
              if n < 138 then
                if n < 136 then
                  if n < 135 then
                    if n = 134 then 7∈D.hold 3 else False
                  else
                    if n = 135 then FullSix.route D 0 4 else False
                else
                  if n < 137 then
                    if n = 136 then 1∈D.hold 4 else False
                  else
                    if n = 137 then 2∈D.hold 4 else False
              else
                if n < 140 then
                  if n < 139 then
                    if n = 138 then 3∈D.hold 4 else False
                  else
                    if n = 139 then 4∈D.hold 4 else False
                else
                  if n < 141 then
                    if n = 140 then 5∈D.hold 4 else False
                  else
                    if n = 141 then 6∈D.hold 4 else False
            else
              if n < 146 then
                if n < 144 then
                  if n < 143 then
                    if n = 142 then 7∈D.hold 4 else False
                  else
                    if n = 143 then FullSix.route D 0 5 else False
                else
                  if n < 145 then
                    if n = 144 then 1∈D.hold 5 else False
                  else
                    if n = 145 then 2∈D.hold 5 else False
              else
                if n < 148 then
                  if n < 147 then
                    if n = 146 then 3∈D.hold 5 else False
                  else
                    if n = 147 then 4∈D.hold 5 else False
                else
                  if n < 149 then
                    if n = 148 then 5∈D.hold 5 else False
                  else
                    if n = 149 then 6∈D.hold 5 else False
          else
            if n < 158 then
              if n < 154 then
                if n < 152 then
                  if n < 151 then
                    if n = 150 then 7∈D.hold 5 else False
                  else
                    if n = 151 then FullSix.hit D 0 1 0 else False
                else
                  if n < 153 then
                    if n = 152 then FullSix.hit D 0 1 1 else False
                  else
                    if n = 153 then FullSix.hit D 0 1 2 else False
              else
                if n < 156 then
                  if n < 155 then
                    if n = 154 then FullSix.hit D 0 1 3 else False
                  else
                    if n = 155 then FullSix.hit D 0 1 4 else False
                else
                  if n < 157 then
                    if n = 156 then FullSix.hit D 0 1 5 else False
                  else
                    if n = 157 then FullSix.hit D 0 2 0 else False
            else
              if n < 162 then
                if n < 160 then
                  if n < 159 then
                    if n = 158 then FullSix.hit D 0 2 1 else False
                  else
                    if n = 159 then FullSix.hit D 0 2 2 else False
                else
                  if n < 161 then
                    if n = 160 then FullSix.hit D 0 2 3 else False
                  else
                    if n = 161 then FullSix.hit D 0 2 4 else False
              else
                if n < 164 then
                  if n < 163 then
                    if n = 162 then FullSix.hit D 0 2 5 else False
                  else
                    if n = 163 then FullSix.hit D 0 3 0 else False
                else
                  if n < 165 then
                    if n = 164 then FullSix.hit D 0 3 1 else False
                  else
                    if n < 166 then
                      if n = 165 then FullSix.hit D 0 3 2 else False
                    else
                      if n = 166 then FullSix.hit D 0 3 3 else False
        else
          if n < 183 then
            if n < 175 then
              if n < 171 then
                if n < 169 then
                  if n < 168 then
                    if n = 167 then FullSix.hit D 0 3 4 else False
                  else
                    if n = 168 then FullSix.hit D 0 3 5 else False
                else
                  if n < 170 then
                    if n = 169 then FullSix.hit D 0 4 0 else False
                  else
                    if n = 170 then FullSix.hit D 0 4 1 else False
              else
                if n < 173 then
                  if n < 172 then
                    if n = 171 then FullSix.hit D 0 4 2 else False
                  else
                    if n = 172 then FullSix.hit D 0 4 3 else False
                else
                  if n < 174 then
                    if n = 173 then FullSix.hit D 0 4 4 else False
                  else
                    if n = 174 then FullSix.hit D 0 4 5 else False
            else
              if n < 179 then
                if n < 177 then
                  if n < 176 then
                    if n = 175 then FullSix.hit D 0 5 0 else False
                  else
                    if n = 176 then FullSix.hit D 0 5 1 else False
                else
                  if n < 178 then
                    if n = 177 then FullSix.hit D 0 5 2 else False
                  else
                    if n = 178 then FullSix.hit D 0 5 3 else False
              else
                if n < 181 then
                  if n < 180 then
                    if n = 179 then FullSix.hit D 0 5 4 else False
                  else
                    if n = 180 then FullSix.hit D 0 5 5 else False
                else
                  if n < 182 then
                    if n = 181 then FullSix.hit D 0 6 0 else False
                  else
                    if n = 182 then FullSix.hit D 0 6 1 else False
          else
            if n < 191 then
              if n < 187 then
                if n < 185 then
                  if n < 184 then
                    if n = 183 then FullSix.hit D 0 6 2 else False
                  else
                    if n = 184 then FullSix.hit D 0 6 3 else False
                else
                  if n < 186 then
                    if n = 185 then FullSix.hit D 0 6 4 else False
                  else
                    if n = 186 then FullSix.hit D 0 6 5 else False
              else
                if n < 189 then
                  if n < 188 then
                    if n = 187 then FullSix.hit D 0 7 0 else False
                  else
                    if n = 188 then FullSix.hit D 0 7 1 else False
                else
                  if n < 190 then
                    if n = 189 then FullSix.hit D 0 7 2 else False
                  else
                    if n = 190 then FullSix.hit D 0 7 3 else False
            else
              if n < 195 then
                if n < 193 then
                  if n < 192 then
                    if n = 191 then FullSix.hit D 0 7 4 else False
                  else
                    if n = 192 then FullSix.hit D 0 7 5 else False
                else
                  if n < 194 then
                    if n = 193 then FullSix.route D 1 0 else False
                  else
                    if n = 194 then FullSix.route D 1 1 else False
              else
                if n < 197 then
                  if n < 196 then
                    if n = 195 then FullSix.route D 1 2 else False
                  else
                    if n = 196 then FullSix.route D 1 3 else False
                else
                  if n < 198 then
                    if n = 197 then FullSix.route D 1 4 else False
                  else
                    if n < 199 then
                      if n = 198 then FullSix.route D 1 5 else False
                    else
                      if n = 199 then FullSix.hit D 1 0 0 else False
      else
        if n < 233 then
          if n < 216 then
            if n < 208 then
              if n < 204 then
                if n < 202 then
                  if n < 201 then
                    if n = 200 then FullSix.hit D 1 0 1 else False
                  else
                    if n = 201 then FullSix.hit D 1 0 2 else False
                else
                  if n < 203 then
                    if n = 202 then FullSix.hit D 1 0 3 else False
                  else
                    if n = 203 then FullSix.hit D 1 0 4 else False
              else
                if n < 206 then
                  if n < 205 then
                    if n = 204 then FullSix.hit D 1 0 5 else False
                  else
                    if n = 205 then FullSix.hit D 1 2 0 else False
                else
                  if n < 207 then
                    if n = 206 then FullSix.hit D 1 2 1 else False
                  else
                    if n = 207 then FullSix.hit D 1 2 2 else False
            else
              if n < 212 then
                if n < 210 then
                  if n < 209 then
                    if n = 208 then FullSix.hit D 1 2 3 else False
                  else
                    if n = 209 then FullSix.hit D 1 2 4 else False
                else
                  if n < 211 then
                    if n = 210 then FullSix.hit D 1 2 5 else False
                  else
                    if n = 211 then FullSix.hit D 1 3 0 else False
              else
                if n < 214 then
                  if n < 213 then
                    if n = 212 then FullSix.hit D 1 3 1 else False
                  else
                    if n = 213 then FullSix.hit D 1 3 2 else False
                else
                  if n < 215 then
                    if n = 214 then FullSix.hit D 1 3 3 else False
                  else
                    if n = 215 then FullSix.hit D 1 3 4 else False
          else
            if n < 224 then
              if n < 220 then
                if n < 218 then
                  if n < 217 then
                    if n = 216 then FullSix.hit D 1 3 5 else False
                  else
                    if n = 217 then FullSix.hit D 1 4 0 else False
                else
                  if n < 219 then
                    if n = 218 then FullSix.hit D 1 4 1 else False
                  else
                    if n = 219 then FullSix.hit D 1 4 2 else False
              else
                if n < 222 then
                  if n < 221 then
                    if n = 220 then FullSix.hit D 1 4 3 else False
                  else
                    if n = 221 then FullSix.hit D 1 4 4 else False
                else
                  if n < 223 then
                    if n = 222 then FullSix.hit D 1 4 5 else False
                  else
                    if n = 223 then FullSix.hit D 1 5 0 else False
            else
              if n < 228 then
                if n < 226 then
                  if n < 225 then
                    if n = 224 then FullSix.hit D 1 5 1 else False
                  else
                    if n = 225 then FullSix.hit D 1 5 2 else False
                else
                  if n < 227 then
                    if n = 226 then FullSix.hit D 1 5 3 else False
                  else
                    if n = 227 then FullSix.hit D 1 5 4 else False
              else
                if n < 230 then
                  if n < 229 then
                    if n = 228 then FullSix.hit D 1 5 5 else False
                  else
                    if n = 229 then FullSix.hit D 1 6 0 else False
                else
                  if n < 231 then
                    if n = 230 then FullSix.hit D 1 6 1 else False
                  else
                    if n < 232 then
                      if n = 231 then FullSix.hit D 1 6 2 else False
                    else
                      if n = 232 then FullSix.hit D 1 6 3 else False
        else
          if n < 250 then
            if n < 241 then
              if n < 237 then
                if n < 235 then
                  if n < 234 then
                    if n = 233 then FullSix.hit D 1 6 4 else False
                  else
                    if n = 234 then FullSix.hit D 1 6 5 else False
                else
                  if n < 236 then
                    if n = 235 then FullSix.hit D 1 7 0 else False
                  else
                    if n = 236 then FullSix.hit D 1 7 1 else False
              else
                if n < 239 then
                  if n < 238 then
                    if n = 237 then FullSix.hit D 1 7 2 else False
                  else
                    if n = 238 then FullSix.hit D 1 7 3 else False
                else
                  if n < 240 then
                    if n = 239 then FullSix.hit D 1 7 4 else False
                  else
                    if n = 240 then FullSix.hit D 1 7 5 else False
            else
              if n < 245 then
                if n < 243 then
                  if n < 242 then
                    if n = 241 then FullSix.route D 2 0 else False
                  else
                    if n = 242 then FullSix.route D 2 1 else False
                else
                  if n < 244 then
                    if n = 243 then FullSix.route D 2 2 else False
                  else
                    if n = 244 then FullSix.route D 2 3 else False
              else
                if n < 247 then
                  if n < 246 then
                    if n = 245 then FullSix.route D 2 4 else False
                  else
                    if n = 246 then FullSix.route D 2 5 else False
                else
                  if n < 248 then
                    if n = 247 then FullSix.hit D 2 0 0 else False
                  else
                    if n < 249 then
                      if n = 248 then FullSix.hit D 2 0 1 else False
                    else
                      if n = 249 then FullSix.hit D 2 0 2 else False
          else
            if n < 258 then
              if n < 254 then
                if n < 252 then
                  if n < 251 then
                    if n = 250 then FullSix.hit D 2 0 3 else False
                  else
                    if n = 251 then FullSix.hit D 2 0 4 else False
                else
                  if n < 253 then
                    if n = 252 then FullSix.hit D 2 0 5 else False
                  else
                    if n = 253 then FullSix.hit D 2 1 0 else False
              else
                if n < 256 then
                  if n < 255 then
                    if n = 254 then FullSix.hit D 2 1 1 else False
                  else
                    if n = 255 then FullSix.hit D 2 1 2 else False
                else
                  if n < 257 then
                    if n = 256 then FullSix.hit D 2 1 3 else False
                  else
                    if n = 257 then FullSix.hit D 2 1 4 else False
            else
              if n < 262 then
                if n < 260 then
                  if n < 259 then
                    if n = 258 then FullSix.hit D 2 1 5 else False
                  else
                    if n = 259 then FullSix.hit D 2 3 0 else False
                else
                  if n < 261 then
                    if n = 260 then FullSix.hit D 2 3 1 else False
                  else
                    if n = 261 then FullSix.hit D 2 3 2 else False
              else
                if n < 264 then
                  if n < 263 then
                    if n = 262 then FullSix.hit D 2 3 3 else False
                  else
                    if n = 263 then FullSix.hit D 2 3 4 else False
                else
                  if n < 265 then
                    if n = 264 then FullSix.hit D 2 3 5 else False
                  else
                    if n < 266 then
                      if n = 265 then FullSix.hit D 2 4 0 else False
                    else
                      if n = 266 then FullSix.hit D 2 4 1 else False
  else
    if n < 400 then
      if n < 333 then
        if n < 300 then
          if n < 283 then
            if n < 275 then
              if n < 271 then
                if n < 269 then
                  if n < 268 then
                    if n = 267 then FullSix.hit D 2 4 2 else False
                  else
                    if n = 268 then FullSix.hit D 2 4 3 else False
                else
                  if n < 270 then
                    if n = 269 then FullSix.hit D 2 4 4 else False
                  else
                    if n = 270 then FullSix.hit D 2 4 5 else False
              else
                if n < 273 then
                  if n < 272 then
                    if n = 271 then FullSix.hit D 2 5 0 else False
                  else
                    if n = 272 then FullSix.hit D 2 5 1 else False
                else
                  if n < 274 then
                    if n = 273 then FullSix.hit D 2 5 2 else False
                  else
                    if n = 274 then FullSix.hit D 2 5 3 else False
            else
              if n < 279 then
                if n < 277 then
                  if n < 276 then
                    if n = 275 then FullSix.hit D 2 5 4 else False
                  else
                    if n = 276 then FullSix.hit D 2 5 5 else False
                else
                  if n < 278 then
                    if n = 277 then FullSix.hit D 2 6 0 else False
                  else
                    if n = 278 then FullSix.hit D 2 6 1 else False
              else
                if n < 281 then
                  if n < 280 then
                    if n = 279 then FullSix.hit D 2 6 2 else False
                  else
                    if n = 280 then FullSix.hit D 2 6 3 else False
                else
                  if n < 282 then
                    if n = 281 then FullSix.hit D 2 6 4 else False
                  else
                    if n = 282 then FullSix.hit D 2 6 5 else False
          else
            if n < 291 then
              if n < 287 then
                if n < 285 then
                  if n < 284 then
                    if n = 283 then FullSix.hit D 2 7 0 else False
                  else
                    if n = 284 then FullSix.hit D 2 7 1 else False
                else
                  if n < 286 then
                    if n = 285 then FullSix.hit D 2 7 2 else False
                  else
                    if n = 286 then FullSix.hit D 2 7 3 else False
              else
                if n < 289 then
                  if n < 288 then
                    if n = 287 then FullSix.hit D 2 7 4 else False
                  else
                    if n = 288 then FullSix.hit D 2 7 5 else False
                else
                  if n < 290 then
                    if n = 289 then FullSix.route D 3 0 else False
                  else
                    if n = 290 then FullSix.route D 3 1 else False
            else
              if n < 295 then
                if n < 293 then
                  if n < 292 then
                    if n = 291 then FullSix.route D 3 2 else False
                  else
                    if n = 292 then FullSix.route D 3 3 else False
                else
                  if n < 294 then
                    if n = 293 then FullSix.route D 3 4 else False
                  else
                    if n = 294 then FullSix.route D 3 5 else False
              else
                if n < 297 then
                  if n < 296 then
                    if n = 295 then FullSix.hit D 3 0 0 else False
                  else
                    if n = 296 then FullSix.hit D 3 0 1 else False
                else
                  if n < 298 then
                    if n = 297 then FullSix.hit D 3 0 2 else False
                  else
                    if n < 299 then
                      if n = 298 then FullSix.hit D 3 0 3 else False
                    else
                      if n = 299 then FullSix.hit D 3 0 4 else False
        else
          if n < 316 then
            if n < 308 then
              if n < 304 then
                if n < 302 then
                  if n < 301 then
                    if n = 300 then FullSix.hit D 3 0 5 else False
                  else
                    if n = 301 then FullSix.hit D 3 1 0 else False
                else
                  if n < 303 then
                    if n = 302 then FullSix.hit D 3 1 1 else False
                  else
                    if n = 303 then FullSix.hit D 3 1 2 else False
              else
                if n < 306 then
                  if n < 305 then
                    if n = 304 then FullSix.hit D 3 1 3 else False
                  else
                    if n = 305 then FullSix.hit D 3 1 4 else False
                else
                  if n < 307 then
                    if n = 306 then FullSix.hit D 3 1 5 else False
                  else
                    if n = 307 then FullSix.hit D 3 2 0 else False
            else
              if n < 312 then
                if n < 310 then
                  if n < 309 then
                    if n = 308 then FullSix.hit D 3 2 1 else False
                  else
                    if n = 309 then FullSix.hit D 3 2 2 else False
                else
                  if n < 311 then
                    if n = 310 then FullSix.hit D 3 2 3 else False
                  else
                    if n = 311 then FullSix.hit D 3 2 4 else False
              else
                if n < 314 then
                  if n < 313 then
                    if n = 312 then FullSix.hit D 3 2 5 else False
                  else
                    if n = 313 then FullSix.hit D 3 4 0 else False
                else
                  if n < 315 then
                    if n = 314 then FullSix.hit D 3 4 1 else False
                  else
                    if n = 315 then FullSix.hit D 3 4 2 else False
          else
            if n < 324 then
              if n < 320 then
                if n < 318 then
                  if n < 317 then
                    if n = 316 then FullSix.hit D 3 4 3 else False
                  else
                    if n = 317 then FullSix.hit D 3 4 4 else False
                else
                  if n < 319 then
                    if n = 318 then FullSix.hit D 3 4 5 else False
                  else
                    if n = 319 then FullSix.hit D 3 5 0 else False
              else
                if n < 322 then
                  if n < 321 then
                    if n = 320 then FullSix.hit D 3 5 1 else False
                  else
                    if n = 321 then FullSix.hit D 3 5 2 else False
                else
                  if n < 323 then
                    if n = 322 then FullSix.hit D 3 5 3 else False
                  else
                    if n = 323 then FullSix.hit D 3 5 4 else False
            else
              if n < 328 then
                if n < 326 then
                  if n < 325 then
                    if n = 324 then FullSix.hit D 3 5 5 else False
                  else
                    if n = 325 then FullSix.hit D 3 6 0 else False
                else
                  if n < 327 then
                    if n = 326 then FullSix.hit D 3 6 1 else False
                  else
                    if n = 327 then FullSix.hit D 3 6 2 else False
              else
                if n < 330 then
                  if n < 329 then
                    if n = 328 then FullSix.hit D 3 6 3 else False
                  else
                    if n = 329 then FullSix.hit D 3 6 4 else False
                else
                  if n < 331 then
                    if n = 330 then FullSix.hit D 3 6 5 else False
                  else
                    if n < 332 then
                      if n = 331 then FullSix.hit D 3 7 0 else False
                    else
                      if n = 332 then FullSix.hit D 3 7 1 else False
      else
        if n < 366 then
          if n < 349 then
            if n < 341 then
              if n < 337 then
                if n < 335 then
                  if n < 334 then
                    if n = 333 then FullSix.hit D 3 7 2 else False
                  else
                    if n = 334 then FullSix.hit D 3 7 3 else False
                else
                  if n < 336 then
                    if n = 335 then FullSix.hit D 3 7 4 else False
                  else
                    if n = 336 then FullSix.hit D 3 7 5 else False
              else
                if n < 339 then
                  if n < 338 then
                    if n = 337 then FullSix.route D 4 0 else False
                  else
                    if n = 338 then FullSix.route D 4 1 else False
                else
                  if n < 340 then
                    if n = 339 then FullSix.route D 4 2 else False
                  else
                    if n = 340 then FullSix.route D 4 3 else False
            else
              if n < 345 then
                if n < 343 then
                  if n < 342 then
                    if n = 341 then FullSix.route D 4 4 else False
                  else
                    if n = 342 then FullSix.route D 4 5 else False
                else
                  if n < 344 then
                    if n = 343 then FullSix.hit D 4 0 0 else False
                  else
                    if n = 344 then FullSix.hit D 4 0 1 else False
              else
                if n < 347 then
                  if n < 346 then
                    if n = 345 then FullSix.hit D 4 0 2 else False
                  else
                    if n = 346 then FullSix.hit D 4 0 3 else False
                else
                  if n < 348 then
                    if n = 347 then FullSix.hit D 4 0 4 else False
                  else
                    if n = 348 then FullSix.hit D 4 0 5 else False
          else
            if n < 357 then
              if n < 353 then
                if n < 351 then
                  if n < 350 then
                    if n = 349 then FullSix.hit D 4 1 0 else False
                  else
                    if n = 350 then FullSix.hit D 4 1 1 else False
                else
                  if n < 352 then
                    if n = 351 then FullSix.hit D 4 1 2 else False
                  else
                    if n = 352 then FullSix.hit D 4 1 3 else False
              else
                if n < 355 then
                  if n < 354 then
                    if n = 353 then FullSix.hit D 4 1 4 else False
                  else
                    if n = 354 then FullSix.hit D 4 1 5 else False
                else
                  if n < 356 then
                    if n = 355 then FullSix.hit D 4 2 0 else False
                  else
                    if n = 356 then FullSix.hit D 4 2 1 else False
            else
              if n < 361 then
                if n < 359 then
                  if n < 358 then
                    if n = 357 then FullSix.hit D 4 2 2 else False
                  else
                    if n = 358 then FullSix.hit D 4 2 3 else False
                else
                  if n < 360 then
                    if n = 359 then FullSix.hit D 4 2 4 else False
                  else
                    if n = 360 then FullSix.hit D 4 2 5 else False
              else
                if n < 363 then
                  if n < 362 then
                    if n = 361 then FullSix.hit D 4 3 0 else False
                  else
                    if n = 362 then FullSix.hit D 4 3 1 else False
                else
                  if n < 364 then
                    if n = 363 then FullSix.hit D 4 3 2 else False
                  else
                    if n < 365 then
                      if n = 364 then FullSix.hit D 4 3 3 else False
                    else
                      if n = 365 then FullSix.hit D 4 3 4 else False
        else
          if n < 383 then
            if n < 374 then
              if n < 370 then
                if n < 368 then
                  if n < 367 then
                    if n = 366 then FullSix.hit D 4 3 5 else False
                  else
                    if n = 367 then FullSix.hit D 4 5 0 else False
                else
                  if n < 369 then
                    if n = 368 then FullSix.hit D 4 5 1 else False
                  else
                    if n = 369 then FullSix.hit D 4 5 2 else False
              else
                if n < 372 then
                  if n < 371 then
                    if n = 370 then FullSix.hit D 4 5 3 else False
                  else
                    if n = 371 then FullSix.hit D 4 5 4 else False
                else
                  if n < 373 then
                    if n = 372 then FullSix.hit D 4 5 5 else False
                  else
                    if n = 373 then FullSix.hit D 4 6 0 else False
            else
              if n < 378 then
                if n < 376 then
                  if n < 375 then
                    if n = 374 then FullSix.hit D 4 6 1 else False
                  else
                    if n = 375 then FullSix.hit D 4 6 2 else False
                else
                  if n < 377 then
                    if n = 376 then FullSix.hit D 4 6 3 else False
                  else
                    if n = 377 then FullSix.hit D 4 6 4 else False
              else
                if n < 380 then
                  if n < 379 then
                    if n = 378 then FullSix.hit D 4 6 5 else False
                  else
                    if n = 379 then FullSix.hit D 4 7 0 else False
                else
                  if n < 381 then
                    if n = 380 then FullSix.hit D 4 7 1 else False
                  else
                    if n < 382 then
                      if n = 381 then FullSix.hit D 4 7 2 else False
                    else
                      if n = 382 then FullSix.hit D 4 7 3 else False
          else
            if n < 391 then
              if n < 387 then
                if n < 385 then
                  if n < 384 then
                    if n = 383 then FullSix.hit D 4 7 4 else False
                  else
                    if n = 384 then FullSix.hit D 4 7 5 else False
                else
                  if n < 386 then
                    if n = 385 then FullSix.route D 5 0 else False
                  else
                    if n = 386 then FullSix.route D 5 1 else False
              else
                if n < 389 then
                  if n < 388 then
                    if n = 387 then FullSix.route D 5 2 else False
                  else
                    if n = 388 then FullSix.route D 5 3 else False
                else
                  if n < 390 then
                    if n = 389 then FullSix.route D 5 4 else False
                  else
                    if n = 390 then FullSix.route D 5 5 else False
            else
              if n < 395 then
                if n < 393 then
                  if n < 392 then
                    if n = 391 then FullSix.hit D 5 0 0 else False
                  else
                    if n = 392 then FullSix.hit D 5 0 1 else False
                else
                  if n < 394 then
                    if n = 393 then FullSix.hit D 5 0 2 else False
                  else
                    if n = 394 then FullSix.hit D 5 0 3 else False
              else
                if n < 397 then
                  if n < 396 then
                    if n = 395 then FullSix.hit D 5 0 4 else False
                  else
                    if n = 396 then FullSix.hit D 5 0 5 else False
                else
                  if n < 398 then
                    if n = 397 then FullSix.hit D 5 1 0 else False
                  else
                    if n < 399 then
                      if n = 398 then FullSix.hit D 5 1 1 else False
                    else
                      if n = 399 then FullSix.hit D 5 1 2 else False
    else
      if n < 466 then
        if n < 433 then
          if n < 416 then
            if n < 408 then
              if n < 404 then
                if n < 402 then
                  if n < 401 then
                    if n = 400 then FullSix.hit D 5 1 3 else False
                  else
                    if n = 401 then FullSix.hit D 5 1 4 else False
                else
                  if n < 403 then
                    if n = 402 then FullSix.hit D 5 1 5 else False
                  else
                    if n = 403 then FullSix.hit D 5 2 0 else False
              else
                if n < 406 then
                  if n < 405 then
                    if n = 404 then FullSix.hit D 5 2 1 else False
                  else
                    if n = 405 then FullSix.hit D 5 2 2 else False
                else
                  if n < 407 then
                    if n = 406 then FullSix.hit D 5 2 3 else False
                  else
                    if n = 407 then FullSix.hit D 5 2 4 else False
            else
              if n < 412 then
                if n < 410 then
                  if n < 409 then
                    if n = 408 then FullSix.hit D 5 2 5 else False
                  else
                    if n = 409 then FullSix.hit D 5 3 0 else False
                else
                  if n < 411 then
                    if n = 410 then FullSix.hit D 5 3 1 else False
                  else
                    if n = 411 then FullSix.hit D 5 3 2 else False
              else
                if n < 414 then
                  if n < 413 then
                    if n = 412 then FullSix.hit D 5 3 3 else False
                  else
                    if n = 413 then FullSix.hit D 5 3 4 else False
                else
                  if n < 415 then
                    if n = 414 then FullSix.hit D 5 3 5 else False
                  else
                    if n = 415 then FullSix.hit D 5 4 0 else False
          else
            if n < 424 then
              if n < 420 then
                if n < 418 then
                  if n < 417 then
                    if n = 416 then FullSix.hit D 5 4 1 else False
                  else
                    if n = 417 then FullSix.hit D 5 4 2 else False
                else
                  if n < 419 then
                    if n = 418 then FullSix.hit D 5 4 3 else False
                  else
                    if n = 419 then FullSix.hit D 5 4 4 else False
              else
                if n < 422 then
                  if n < 421 then
                    if n = 420 then FullSix.hit D 5 4 5 else False
                  else
                    if n = 421 then FullSix.hit D 5 6 0 else False
                else
                  if n < 423 then
                    if n = 422 then FullSix.hit D 5 6 1 else False
                  else
                    if n = 423 then FullSix.hit D 5 6 2 else False
            else
              if n < 428 then
                if n < 426 then
                  if n < 425 then
                    if n = 424 then FullSix.hit D 5 6 3 else False
                  else
                    if n = 425 then FullSix.hit D 5 6 4 else False
                else
                  if n < 427 then
                    if n = 426 then FullSix.hit D 5 6 5 else False
                  else
                    if n = 427 then FullSix.hit D 5 7 0 else False
              else
                if n < 430 then
                  if n < 429 then
                    if n = 428 then FullSix.hit D 5 7 1 else False
                  else
                    if n = 429 then FullSix.hit D 5 7 2 else False
                else
                  if n < 431 then
                    if n = 430 then FullSix.hit D 5 7 3 else False
                  else
                    if n < 432 then
                      if n = 431 then FullSix.hit D 5 7 4 else False
                    else
                      if n = 432 then FullSix.hit D 5 7 5 else False
        else
          if n < 449 then
            if n < 441 then
              if n < 437 then
                if n < 435 then
                  if n < 434 then
                    if n = 433 then 0∈D.ownMiss 6 else False
                  else
                    if n = 434 then 1∈D.ownMiss 6 else False
                else
                  if n < 436 then
                    if n = 435 then 2∈D.ownMiss 6 else False
                  else
                    if n = 436 then 3∈D.ownMiss 6 else False
              else
                if n < 439 then
                  if n < 438 then
                    if n = 437 then 4∈D.ownMiss 6 else False
                  else
                    if n = 438 then 5∈D.ownMiss 6 else False
                else
                  if n < 440 then
                    if n = 439 then 6∈D.ownMiss 6 else False
                  else
                    if n = 440 then 7∈D.ownMiss 6 else False
            else
              if n < 445 then
                if n < 443 then
                  if n < 442 then
                    if n = 441 then FullSix.hit D 6 0 0 else False
                  else
                    if n = 442 then FullSix.hit D 6 0 1 else False
                else
                  if n < 444 then
                    if n = 443 then FullSix.hit D 6 0 2 else False
                  else
                    if n = 444 then FullSix.hit D 6 0 3 else False
              else
                if n < 447 then
                  if n < 446 then
                    if n = 445 then FullSix.hit D 6 0 4 else False
                  else
                    if n = 446 then FullSix.hit D 6 0 5 else False
                else
                  if n < 448 then
                    if n = 447 then FullSix.hit D 6 1 0 else False
                  else
                    if n = 448 then FullSix.hit D 6 1 1 else False
          else
            if n < 457 then
              if n < 453 then
                if n < 451 then
                  if n < 450 then
                    if n = 449 then FullSix.hit D 6 1 2 else False
                  else
                    if n = 450 then FullSix.hit D 6 1 3 else False
                else
                  if n < 452 then
                    if n = 451 then FullSix.hit D 6 1 4 else False
                  else
                    if n = 452 then FullSix.hit D 6 1 5 else False
              else
                if n < 455 then
                  if n < 454 then
                    if n = 453 then FullSix.hit D 6 2 0 else False
                  else
                    if n = 454 then FullSix.hit D 6 2 1 else False
                else
                  if n < 456 then
                    if n = 455 then FullSix.hit D 6 2 2 else False
                  else
                    if n = 456 then FullSix.hit D 6 2 3 else False
            else
              if n < 461 then
                if n < 459 then
                  if n < 458 then
                    if n = 457 then FullSix.hit D 6 2 4 else False
                  else
                    if n = 458 then FullSix.hit D 6 2 5 else False
                else
                  if n < 460 then
                    if n = 459 then FullSix.hit D 6 3 0 else False
                  else
                    if n = 460 then FullSix.hit D 6 3 1 else False
              else
                if n < 463 then
                  if n < 462 then
                    if n = 461 then FullSix.hit D 6 3 2 else False
                  else
                    if n = 462 then FullSix.hit D 6 3 3 else False
                else
                  if n < 464 then
                    if n = 463 then FullSix.hit D 6 3 4 else False
                  else
                    if n < 465 then
                      if n = 464 then FullSix.hit D 6 3 5 else False
                    else
                      if n = 465 then FullSix.hit D 6 4 0 else False
      else
        if n < 499 then
          if n < 482 then
            if n < 474 then
              if n < 470 then
                if n < 468 then
                  if n < 467 then
                    if n = 466 then FullSix.hit D 6 4 1 else False
                  else
                    if n = 467 then FullSix.hit D 6 4 2 else False
                else
                  if n < 469 then
                    if n = 468 then FullSix.hit D 6 4 3 else False
                  else
                    if n = 469 then FullSix.hit D 6 4 4 else False
              else
                if n < 472 then
                  if n < 471 then
                    if n = 470 then FullSix.hit D 6 4 5 else False
                  else
                    if n = 471 then FullSix.hit D 6 5 0 else False
                else
                  if n < 473 then
                    if n = 472 then FullSix.hit D 6 5 1 else False
                  else
                    if n = 473 then FullSix.hit D 6 5 2 else False
            else
              if n < 478 then
                if n < 476 then
                  if n < 475 then
                    if n = 474 then FullSix.hit D 6 5 3 else False
                  else
                    if n = 475 then FullSix.hit D 6 5 4 else False
                else
                  if n < 477 then
                    if n = 476 then FullSix.hit D 6 5 5 else False
                  else
                    if n = 477 then FullSix.hit D 6 7 0 else False
              else
                if n < 480 then
                  if n < 479 then
                    if n = 478 then FullSix.hit D 6 7 1 else False
                  else
                    if n = 479 then FullSix.hit D 6 7 2 else False
                else
                  if n < 481 then
                    if n = 480 then FullSix.hit D 6 7 3 else False
                  else
                    if n = 481 then FullSix.hit D 6 7 4 else False
          else
            if n < 490 then
              if n < 486 then
                if n < 484 then
                  if n < 483 then
                    if n = 482 then FullSix.hit D 6 7 5 else False
                  else
                    if n = 483 then 0∈D.ownMiss 7 else False
                else
                  if n < 485 then
                    if n = 484 then 1∈D.ownMiss 7 else False
                  else
                    if n = 485 then 2∈D.ownMiss 7 else False
              else
                if n < 488 then
                  if n < 487 then
                    if n = 486 then 3∈D.ownMiss 7 else False
                  else
                    if n = 487 then 4∈D.ownMiss 7 else False
                else
                  if n < 489 then
                    if n = 488 then 5∈D.ownMiss 7 else False
                  else
                    if n = 489 then 6∈D.ownMiss 7 else False
            else
              if n < 494 then
                if n < 492 then
                  if n < 491 then
                    if n = 490 then 7∈D.ownMiss 7 else False
                  else
                    if n = 491 then FullSix.hit D 7 0 0 else False
                else
                  if n < 493 then
                    if n = 492 then FullSix.hit D 7 0 1 else False
                  else
                    if n = 493 then FullSix.hit D 7 0 2 else False
              else
                if n < 496 then
                  if n < 495 then
                    if n = 494 then FullSix.hit D 7 0 3 else False
                  else
                    if n = 495 then FullSix.hit D 7 0 4 else False
                else
                  if n < 497 then
                    if n = 496 then FullSix.hit D 7 0 5 else False
                  else
                    if n < 498 then
                      if n = 497 then FullSix.hit D 7 1 0 else False
                    else
                      if n = 498 then FullSix.hit D 7 1 1 else False
        else
          if n < 516 then
            if n < 507 then
              if n < 503 then
                if n < 501 then
                  if n < 500 then
                    if n = 499 then FullSix.hit D 7 1 2 else False
                  else
                    if n = 500 then FullSix.hit D 7 1 3 else False
                else
                  if n < 502 then
                    if n = 501 then FullSix.hit D 7 1 4 else False
                  else
                    if n = 502 then FullSix.hit D 7 1 5 else False
              else
                if n < 505 then
                  if n < 504 then
                    if n = 503 then FullSix.hit D 7 2 0 else False
                  else
                    if n = 504 then FullSix.hit D 7 2 1 else False
                else
                  if n < 506 then
                    if n = 505 then FullSix.hit D 7 2 2 else False
                  else
                    if n = 506 then FullSix.hit D 7 2 3 else False
            else
              if n < 511 then
                if n < 509 then
                  if n < 508 then
                    if n = 507 then FullSix.hit D 7 2 4 else False
                  else
                    if n = 508 then FullSix.hit D 7 2 5 else False
                else
                  if n < 510 then
                    if n = 509 then FullSix.hit D 7 3 0 else False
                  else
                    if n = 510 then FullSix.hit D 7 3 1 else False
              else
                if n < 513 then
                  if n < 512 then
                    if n = 511 then FullSix.hit D 7 3 2 else False
                  else
                    if n = 512 then FullSix.hit D 7 3 3 else False
                else
                  if n < 514 then
                    if n = 513 then FullSix.hit D 7 3 4 else False
                  else
                    if n < 515 then
                      if n = 514 then FullSix.hit D 7 3 5 else False
                    else
                      if n = 515 then FullSix.hit D 7 4 0 else False
          else
            if n < 524 then
              if n < 520 then
                if n < 518 then
                  if n < 517 then
                    if n = 516 then FullSix.hit D 7 4 1 else False
                  else
                    if n = 517 then FullSix.hit D 7 4 2 else False
                else
                  if n < 519 then
                    if n = 518 then FullSix.hit D 7 4 3 else False
                  else
                    if n = 519 then FullSix.hit D 7 4 4 else False
              else
                if n < 522 then
                  if n < 521 then
                    if n = 520 then FullSix.hit D 7 4 5 else False
                  else
                    if n = 521 then FullSix.hit D 7 5 0 else False
                else
                  if n < 523 then
                    if n = 522 then FullSix.hit D 7 5 1 else False
                  else
                    if n = 523 then FullSix.hit D 7 5 2 else False
            else
              if n < 528 then
                if n < 526 then
                  if n < 525 then
                    if n = 524 then FullSix.hit D 7 5 3 else False
                  else
                    if n = 525 then FullSix.hit D 7 5 4 else False
                else
                  if n < 527 then
                    if n = 526 then FullSix.hit D 7 5 5 else False
                  else
                    if n = 527 then FullSix.hit D 7 6 0 else False
              else
                if n < 530 then
                  if n < 529 then
                    if n = 528 then FullSix.hit D 7 6 1 else False
                  else
                    if n = 529 then FullSix.hit D 7 6 2 else False
                else
                  if n < 531 then
                    if n = 530 then FullSix.hit D 7 6 3 else False
                  else
                    if n < 532 then
                      if n = 531 then FullSix.hit D 7 6 4 else False
                    else
                      if n = 532 then FullSix.hit D 7 6 5 else False
theorem cutPPPP {P0 P1 P2 P3 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → False) : P0 ∨ P1 ∨ P2 ∨ P3 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (False.elim (bad a0 a1 a2 a3)) else (let z := a3; (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPPP {P0 P1 P2 P3 P4 P5 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPPPP {P0 P1 P2 P3 P4 P5 P6 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → ¬ P6 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ P6 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : ¬ P6 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6)) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPPPNP {P0 P1 P2 P3 P4 P5 P6 P7 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → P6 → ¬ P7 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ ¬ P6 ∨ P7 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : P6 then (if a7 : ¬ P7 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7)) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPPPNNNP {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → P6 → P7 → P8 → ¬ P9 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ ¬ P6 ∨ ¬ P7 ∨ ¬ P8 ∨ P9 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : P6 then (if a7 : P7 then (if a8 : P8 then (if a9 : ¬ P9 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) else (let z := a9; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))))) else (let z := a8; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPNP {P0 P1 P2 P3 P4 P5 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → P4 → ¬ P5 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ ¬ P4 ∨ P5 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : P4 then (if a5 : ¬ P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPNNPPNP {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → P4 → P5 → ¬ P6 → ¬ P7 → P8 → ¬ P9 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ ¬ P4 ∨ ¬ P5 ∨ P6 ∨ P7 ∨ ¬ P8 ∨ P9 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : P4 then (if a5 : P5 then (if a6 : ¬ P6 then (if a7 : ¬ P7 then (if a8 : P8 then (if a9 : ¬ P9 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) else (let z := a9; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))))) else (let z := a8; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPNNNP {P0 P1 P2 P3 P4 P5 P6 P7 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → P4 → P5 → P6 → ¬ P7 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ ¬ P4 ∨ ¬ P5 ∨ ¬ P6 ∨ P7 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : P4 then (if a5 : P5 then (if a6 : P6 then (if a7 : ¬ P7 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7)) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPNNNNNP {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → P4 → P5 → P6 → P7 → P8 → ¬ P9 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ ¬ P4 ∨ ¬ P5 ∨ ¬ P6 ∨ ¬ P7 ∨ ¬ P8 ∨ P9 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : P4 then (if a5 : P5 then (if a6 : P6 then (if a7 : P7 then (if a8 : P8 then (if a9 : ¬ P9 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) else (let z := a9; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))))) else (let z := a8; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPNP {P0 P1 P2 P3 : Prop} (bad : ¬ P0 → ¬ P1 → P2 → ¬ P3 → False) : P0 ∨ P1 ∨ ¬ P2 ∨ P3 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : P2 then (if a3 : ¬ P3 then (False.elim (bad a0 a1 a2 a3)) else (let z := a3; (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPNNPPPPNP {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop} (bad : ¬ P0 → ¬ P1 → P2 → P3 → ¬ P4 → ¬ P5 → ¬ P6 → ¬ P7 → P8 → ¬ P9 → False) : P0 ∨ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ P4 ∨ P5 ∨ P6 ∨ P7 ∨ ¬ P8 ∨ P9 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : ¬ P6 then (if a7 : ¬ P7 then (if a8 : P8 then (if a9 : ¬ P9 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) else (let z := a9; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))))) else (let z := a8; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPNNPPNP {P0 P1 P2 P3 P4 P5 P6 P7 : Prop} (bad : ¬ P0 → ¬ P1 → P2 → P3 → ¬ P4 → ¬ P5 → P6 → ¬ P7 → False) : P0 ∨ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ P4 ∨ P5 ∨ ¬ P6 ∨ P7 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : P6 then (if a7 : ¬ P7 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7)) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPNNPPNNNP {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop} (bad : ¬ P0 → ¬ P1 → P2 → P3 → ¬ P4 → ¬ P5 → P6 → P7 → P8 → ¬ P9 → False) : P0 ∨ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ P4 ∨ P5 ∨ ¬ P6 ∨ ¬ P7 ∨ ¬ P8 ∨ P9 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : P6 then (if a7 : P7 then (if a8 : P8 then (if a9 : ¬ P9 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) else (let z := a9; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))))) else (let z := a8; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPNNNP {P0 P1 P2 P3 P4 P5 : Prop} (bad : ¬ P0 → ¬ P1 → P2 → P3 → P4 → ¬ P5 → False) : P0 ∨ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ ¬ P4 ∨ P5 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : P4 then (if a5 : ¬ P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPNNNNPPNP {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop} (bad : ¬ P0 → ¬ P1 → P2 → P3 → P4 → P5 → ¬ P6 → ¬ P7 → P8 → ¬ P9 → False) : P0 ∨ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ ¬ P4 ∨ ¬ P5 ∨ P6 ∨ P7 ∨ ¬ P8 ∨ P9 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : P4 then (if a5 : P5 then (if a6 : ¬ P6 then (if a7 : ¬ P7 then (if a8 : P8 then (if a9 : ¬ P9 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) else (let z := a9; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))))) else (let z := a8; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPNNNNNP {P0 P1 P2 P3 P4 P5 P6 P7 : Prop} (bad : ¬ P0 → ¬ P1 → P2 → P3 → P4 → P5 → P6 → ¬ P7 → False) : P0 ∨ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ ¬ P4 ∨ ¬ P5 ∨ ¬ P6 ∨ P7 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : P4 then (if a5 : P5 then (if a6 : P6 then (if a7 : ¬ P7 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7)) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutNP {P0 P1 : Prop} (bad : P0 → ¬ P1 → False) : ¬ P0 ∨ P1 := by
  classical
  exact if a0 : P0 then (if a1 : ¬ P1 then (False.elim (bad a0 a1)) else (let z := a1; (Or.inr (Classical.byContradiction (fun n => z n))))) else (let z := a0; (Or.inl z))

theorem cutNN {P0 P1 : Prop} (bad : P0 → P1 → False) : ¬ P0 ∨ ¬ P1 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (False.elim (bad a0 a1)) else (let z := a1; (Or.inr z))) else (let z := a0; (Or.inl z))

theorem cutNNP {P0 P1 P2 : Prop} (bad : P0 → P1 → ¬ P2 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (False.elim (bad a0 a1 a2)) else (let z := a2; (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNPPPPPPNP {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop} (bad : P0 → P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → ¬ P6 → ¬ P7 → P8 → ¬ P9 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ P6 ∨ P7 ∨ ¬ P8 ∨ P9 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : ¬ P6 then (if a7 : ¬ P7 then (if a8 : P8 then (if a9 : ¬ P9 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) else (let z := a9; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))))) else (let z := a8; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNPPPPNP {P0 P1 P2 P3 P4 P5 P6 P7 : Prop} (bad : P0 → P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → P6 → ¬ P7 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ ¬ P6 ∨ P7 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : P6 then (if a7 : ¬ P7 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7)) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNPPNP {P0 P1 P2 P3 P4 P5 : Prop} (bad : P0 → P1 → ¬ P2 → ¬ P3 → P4 → ¬ P5 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 ∨ P3 ∨ ¬ P4 ∨ P5 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : P4 then (if a5 : ¬ P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNPPNNNP {P0 P1 P2 P3 P4 P5 P6 P7 : Prop} (bad : P0 → P1 → ¬ P2 → ¬ P3 → P4 → P5 → P6 → ¬ P7 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 ∨ P3 ∨ ¬ P4 ∨ ¬ P5 ∨ ¬ P6 ∨ P7 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : P4 then (if a5 : P5 then (if a6 : P6 then (if a7 : ¬ P7 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7)) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNN {P0 P1 P2 : Prop} (bad : P0 → P1 → P2 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (False.elim (bad a0 a1 a2)) else (let z := a2; (Or.inr (Or.inr z)))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNP {P0 P1 P2 P3 : Prop} (bad : P0 → P1 → P2 → ¬ P3 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ P3 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : ¬ P3 then (False.elim (bad a0 a1 a2 a3)) else (let z := a3; (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNN {P0 P1 P2 P3 : Prop} (bad : P0 → P1 → P2 → P3 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (False.elim (bad a0 a1 a2 a3)) else (let z := a3; (Or.inr (Or.inr (Or.inr z))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNNPPPPNP {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop} (bad : P0 → P1 → P2 → P3 → ¬ P4 → ¬ P5 → ¬ P6 → ¬ P7 → P8 → ¬ P9 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ P4 ∨ P5 ∨ P6 ∨ P7 ∨ ¬ P8 ∨ P9 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : ¬ P6 then (if a7 : ¬ P7 then (if a8 : P8 then (if a9 : ¬ P9 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) else (let z := a9; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))))) else (let z := a8; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNNPPNP {P0 P1 P2 P3 P4 P5 P6 P7 : Prop} (bad : P0 → P1 → P2 → P3 → ¬ P4 → ¬ P5 → P6 → ¬ P7 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ P4 ∨ P5 ∨ ¬ P6 ∨ P7 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : P6 then (if a7 : ¬ P7 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7)) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNNNP {P0 P1 P2 P3 P4 P5 : Prop} (bad : P0 → P1 → P2 → P3 → P4 → ¬ P5 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ ¬ P4 ∨ P5 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : P4 then (if a5 : ¬ P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

end Cached8101.FW71Trace
