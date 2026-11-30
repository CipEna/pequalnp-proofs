import PEqualNP.Research.L_meta_8101.L_meta_8101_CorePairTarget
import PEqualNP.Research.L_meta_8101.L_meta_8101_MT641TraceInput
namespace Cached8101.MT641Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
def value {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨6,4,1⟩ : Shape)) (n : Nat) : Prop :=
  if n < 727 then
    if n < 364 then
      if n < 182 then
        if n < 91 then
          if n < 46 then
            if n < 23 then
              if n < 12 then
                if n < 6 then
                  if n < 3 then
                    if n < 2 then
                      if n = 1 then edge J.toIndex 0 0 else False
                    else
                      if n = 2 then edge J.toIndex 0 1 else False
                  else
                    if n < 4 then
                      if n = 3 then edge J.toIndex 1 0 else False
                    else
                      if n < 5 then
                        if n = 4 then edge J.toIndex 1 1 else False
                      else
                        if n = 5 then edge J.toIndex 0 2 else False
                else
                  if n < 9 then
                    if n < 7 then
                      if n = 6 then edge J.toIndex 1 2 else False
                    else
                      if n < 8 then
                        if n = 7 then edge J.toIndex 0 3 else False
                      else
                        if n = 8 then edge J.toIndex 1 3 else False
                  else
                    if n < 10 then
                      if n = 9 then edge J.toIndex 0 4 else False
                    else
                      if n < 11 then
                        if n = 10 then edge J.toIndex 1 4 else False
                      else
                        if n = 11 then edge J.toIndex 0 5 else False
              else
                if n < 17 then
                  if n < 14 then
                    if n < 13 then
                      if n = 12 then edge J.toIndex 1 5 else False
                    else
                      if n = 13 then edge J.toIndex 0 6 else False
                  else
                    if n < 15 then
                      if n = 14 then edge J.toIndex 1 6 else False
                    else
                      if n < 16 then
                        if n = 15 then edge J.toIndex 2 0 else False
                      else
                        if n = 16 then edge J.toIndex 2 1 else False
                else
                  if n < 20 then
                    if n < 18 then
                      if n = 17 then edge J.toIndex 2 2 else False
                    else
                      if n < 19 then
                        if n = 18 then edge J.toIndex 2 3 else False
                      else
                        if n = 19 then edge J.toIndex 2 4 else False
                  else
                    if n < 21 then
                      if n = 20 then edge J.toIndex 2 5 else False
                    else
                      if n < 22 then
                        if n = 21 then edge J.toIndex 2 6 else False
                      else
                        if n = 22 then edge J.toIndex 3 0 else False
            else
              if n < 34 then
                if n < 28 then
                  if n < 25 then
                    if n < 24 then
                      if n = 23 then edge J.toIndex 3 1 else False
                    else
                      if n = 24 then edge J.toIndex 3 2 else False
                  else
                    if n < 26 then
                      if n = 25 then edge J.toIndex 3 3 else False
                    else
                      if n < 27 then
                        if n = 26 then edge J.toIndex 3 4 else False
                      else
                        if n = 27 then edge J.toIndex 3 5 else False
                else
                  if n < 31 then
                    if n < 29 then
                      if n = 28 then edge J.toIndex 3 6 else False
                    else
                      if n < 30 then
                        if n = 29 then edge J.toIndex 4 0 else False
                      else
                        if n = 30 then edge J.toIndex 4 1 else False
                  else
                    if n < 32 then
                      if n = 31 then edge J.toIndex 4 2 else False
                    else
                      if n < 33 then
                        if n = 32 then edge J.toIndex 4 3 else False
                      else
                        if n = 33 then edge J.toIndex 4 4 else False
              else
                if n < 40 then
                  if n < 37 then
                    if n < 35 then
                      if n = 34 then edge J.toIndex 4 5 else False
                    else
                      if n < 36 then
                        if n = 35 then edge J.toIndex 4 6 else False
                      else
                        if n = 36 then edge J.toIndex 5 0 else False
                  else
                    if n < 38 then
                      if n = 37 then edge J.toIndex 5 1 else False
                    else
                      if n < 39 then
                        if n = 38 then edge J.toIndex 5 2 else False
                      else
                        if n = 39 then edge J.toIndex 5 3 else False
                else
                  if n < 43 then
                    if n < 41 then
                      if n = 40 then edge J.toIndex 5 4 else False
                    else
                      if n < 42 then
                        if n = 41 then edge J.toIndex 5 5 else False
                      else
                        if n = 42 then edge J.toIndex 5 6 else False
                  else
                    if n < 44 then
                      if n = 43 then edge J.toIndex 6 0 else False
                    else
                      if n < 45 then
                        if n = 44 then edge J.toIndex 6 1 else False
                      else
                        if n = 45 then edge J.toIndex 6 2 else False
          else
            if n < 68 then
              if n < 57 then
                if n < 51 then
                  if n < 48 then
                    if n < 47 then
                      if n = 46 then edge J.toIndex 6 3 else False
                    else
                      if n = 47 then edge J.toIndex 6 4 else False
                  else
                    if n < 49 then
                      if n = 48 then edge J.toIndex 6 5 else False
                    else
                      if n < 50 then
                        if n = 49 then edge J.toIndex 6 6 else False
                      else
                        if n = 50 then edge J.toIndex 7 0 else False
                else
                  if n < 54 then
                    if n < 52 then
                      if n = 51 then edge J.toIndex 7 1 else False
                    else
                      if n < 53 then
                        if n = 52 then edge J.toIndex 7 2 else False
                      else
                        if n = 53 then edge J.toIndex 7 3 else False
                  else
                    if n < 55 then
                      if n = 54 then edge J.toIndex 7 4 else False
                    else
                      if n < 56 then
                        if n = 55 then edge J.toIndex 7 5 else False
                      else
                        if n = 56 then edge J.toIndex 7 6 else False
              else
                if n < 62 then
                  if n < 59 then
                    if n < 58 then
                      if n = 57 then edge J.toIndex 8 0 else False
                    else
                      if n = 58 then edge J.toIndex 8 1 else False
                  else
                    if n < 60 then
                      if n = 59 then edge J.toIndex 8 2 else False
                    else
                      if n < 61 then
                        if n = 60 then edge J.toIndex 8 3 else False
                      else
                        if n = 61 then edge J.toIndex 8 4 else False
                else
                  if n < 65 then
                    if n < 63 then
                      if n = 62 then edge J.toIndex 8 5 else False
                    else
                      if n < 64 then
                        if n = 63 then edge J.toIndex 8 6 else False
                      else
                        if n = 64 then edge J.toIndex 9 0 else False
                  else
                    if n < 66 then
                      if n = 65 then edge J.toIndex 9 1 else False
                    else
                      if n < 67 then
                        if n = 66 then edge J.toIndex 9 2 else False
                      else
                        if n = 67 then edge J.toIndex 9 3 else False
            else
              if n < 79 then
                if n < 73 then
                  if n < 70 then
                    if n < 69 then
                      if n = 68 then edge J.toIndex 9 4 else False
                    else
                      if n = 69 then edge J.toIndex 9 5 else False
                  else
                    if n < 71 then
                      if n = 70 then edge J.toIndex 9 6 else False
                    else
                      if n < 72 then
                        if n = 71 then g J.toIndex false 0 4 else False
                      else
                        if n = 72 then g J.toIndex false 1 4 else False
                else
                  if n < 76 then
                    if n < 74 then
                      if n = 73 then g J.toIndex false 2 4 else False
                    else
                      if n < 75 then
                        if n = 74 then g J.toIndex false 3 4 else False
                      else
                        if n = 75 then g J.toIndex false 4 4 else False
                  else
                    if n < 77 then
                      if n = 76 then g J.toIndex false 5 4 else False
                    else
                      if n < 78 then
                        if n = 77 then g J.toIndex false 6 4 else False
                      else
                        if n = 78 then g J.toIndex false 7 4 else False
              else
                if n < 85 then
                  if n < 82 then
                    if n < 80 then
                      if n = 79 then g J.toIndex false 8 4 else False
                    else
                      if n < 81 then
                        if n = 80 then g J.toIndex false 9 4 else False
                      else
                        if n = 81 then g J.toIndex false 0 5 else False
                  else
                    if n < 83 then
                      if n = 82 then g J.toIndex false 1 5 else False
                    else
                      if n < 84 then
                        if n = 83 then g J.toIndex false 2 5 else False
                      else
                        if n = 84 then g J.toIndex false 3 5 else False
                else
                  if n < 88 then
                    if n < 86 then
                      if n = 85 then g J.toIndex false 4 5 else False
                    else
                      if n < 87 then
                        if n = 86 then g J.toIndex false 5 5 else False
                      else
                        if n = 87 then g J.toIndex false 6 5 else False
                  else
                    if n < 89 then
                      if n = 88 then g J.toIndex false 7 5 else False
                    else
                      if n < 90 then
                        if n = 89 then g J.toIndex false 8 5 else False
                      else
                        if n = 90 then g J.toIndex false 9 5 else False
        else
          if n < 136 then
            if n < 113 then
              if n < 102 then
                if n < 96 then
                  if n < 93 then
                    if n < 92 then
                      if n = 91 then g J.toIndex false 0 6 else False
                    else
                      if n = 92 then g J.toIndex false 1 6 else False
                  else
                    if n < 94 then
                      if n = 93 then g J.toIndex false 2 6 else False
                    else
                      if n < 95 then
                        if n = 94 then g J.toIndex false 3 6 else False
                      else
                        if n = 95 then g J.toIndex false 4 6 else False
                else
                  if n < 99 then
                    if n < 97 then
                      if n = 96 then g J.toIndex false 5 6 else False
                    else
                      if n < 98 then
                        if n = 97 then g J.toIndex false 6 6 else False
                      else
                        if n = 98 then g J.toIndex false 7 6 else False
                  else
                    if n < 100 then
                      if n = 99 then g J.toIndex false 8 6 else False
                    else
                      if n < 101 then
                        if n = 100 then g J.toIndex false 9 6 else False
                      else
                        if n = 101 then g J.toIndex false 0 7 else False
              else
                if n < 107 then
                  if n < 104 then
                    if n < 103 then
                      if n = 102 then g J.toIndex false 1 7 else False
                    else
                      if n = 103 then g J.toIndex false 2 7 else False
                  else
                    if n < 105 then
                      if n = 104 then g J.toIndex false 3 7 else False
                    else
                      if n < 106 then
                        if n = 105 then g J.toIndex false 4 7 else False
                      else
                        if n = 106 then g J.toIndex false 5 7 else False
                else
                  if n < 110 then
                    if n < 108 then
                      if n = 107 then g J.toIndex false 6 7 else False
                    else
                      if n < 109 then
                        if n = 108 then g J.toIndex false 7 7 else False
                      else
                        if n = 109 then g J.toIndex false 8 7 else False
                  else
                    if n < 111 then
                      if n = 110 then g J.toIndex false 9 7 else False
                    else
                      if n < 112 then
                        if n = 111 then g J.toIndex false 0 1 else False
                      else
                        if n = 112 then J.r false 0 = 0 else False
            else
              if n < 124 then
                if n < 118 then
                  if n < 115 then
                    if n < 114 then
                      if n = 113 then J.r false 0 = 1 else False
                    else
                      if n = 114 then J.r false 0 = 2 else False
                  else
                    if n < 116 then
                      if n = 115 then J.r false 0 = 3 else False
                    else
                      if n < 117 then
                        if n = 116 then J.r false 0 = 8 else False
                      else
                        if n = 117 then g J.toIndex false 0 0 else False
                else
                  if n < 121 then
                    if n < 119 then
                      if n = 118 then g J.toIndex false 0 2 else False
                    else
                      if n < 120 then
                        if n = 119 then g J.toIndex false 0 3 else False
                      else
                        if n = 120 then g J.toIndex false 0 8 else False
                  else
                    if n < 122 then
                      if n = 121 then ph J.toIndex false 0 0 else False
                    else
                      if n < 123 then
                        if n = 122 then ph J.toIndex false 0 1 else False
                      else
                        if n = 123 then ph J.toIndex false 0 2 else False
              else
                if n < 130 then
                  if n < 127 then
                    if n < 125 then
                      if n = 124 then ph J.toIndex false 0 3 else False
                    else
                      if n < 126 then
                        if n = 125 then pure J.toIndex false 0 else False
                      else
                        if n = 126 then pure J.toIndex false 1 else False
                  else
                    if n < 128 then
                      if n = 127 then pure J.toIndex false 2 else False
                    else
                      if n < 129 then
                        if n = 128 then pure J.toIndex false 3 else False
                      else
                        if n = 129 then g J.toIndex true 0 0 else False
                else
                  if n < 133 then
                    if n < 131 then
                      if n = 130 then g J.toIndex false 1 0 else False
                    else
                      if n < 132 then
                        if n = 131 then g J.toIndex false 2 0 else False
                      else
                        if n = 132 then g J.toIndex false 3 0 else False
                  else
                    if n < 134 then
                      if n = 133 then g J.toIndex false 4 0 else False
                    else
                      if n < 135 then
                        if n = 134 then g J.toIndex false 5 0 else False
                      else
                        if n = 135 then g J.toIndex false 6 0 else False
          else
            if n < 159 then
              if n < 147 then
                if n < 141 then
                  if n < 138 then
                    if n < 137 then
                      if n = 136 then g J.toIndex false 7 0 else False
                    else
                      if n = 137 then g J.toIndex false 8 0 else False
                  else
                    if n < 139 then
                      if n = 138 then g J.toIndex false 9 0 else False
                    else
                      if n < 140 then
                        if n = 139 then g J.toIndex true 0 1 else False
                      else
                        if n = 140 then g J.toIndex false 1 1 else False
                else
                  if n < 144 then
                    if n < 142 then
                      if n = 141 then g J.toIndex false 2 1 else False
                    else
                      if n < 143 then
                        if n = 142 then g J.toIndex false 3 1 else False
                      else
                        if n = 143 then g J.toIndex false 4 1 else False
                  else
                    if n < 145 then
                      if n = 144 then g J.toIndex false 5 1 else False
                    else
                      if n < 146 then
                        if n = 145 then g J.toIndex false 6 1 else False
                      else
                        if n = 146 then g J.toIndex false 7 1 else False
              else
                if n < 153 then
                  if n < 150 then
                    if n < 148 then
                      if n = 147 then g J.toIndex false 8 1 else False
                    else
                      if n < 149 then
                        if n = 148 then g J.toIndex false 9 1 else False
                      else
                        if n = 149 then g J.toIndex true 0 2 else False
                  else
                    if n < 151 then
                      if n = 150 then g J.toIndex false 1 2 else False
                    else
                      if n < 152 then
                        if n = 151 then g J.toIndex false 2 2 else False
                      else
                        if n = 152 then g J.toIndex false 3 2 else False
                else
                  if n < 156 then
                    if n < 154 then
                      if n = 153 then g J.toIndex false 4 2 else False
                    else
                      if n < 155 then
                        if n = 154 then g J.toIndex false 5 2 else False
                      else
                        if n = 155 then g J.toIndex false 6 2 else False
                  else
                    if n < 157 then
                      if n = 156 then g J.toIndex false 7 2 else False
                    else
                      if n < 158 then
                        if n = 157 then g J.toIndex false 8 2 else False
                      else
                        if n = 158 then g J.toIndex false 9 2 else False
            else
              if n < 170 then
                if n < 164 then
                  if n < 161 then
                    if n < 160 then
                      if n = 159 then g J.toIndex true 0 3 else False
                    else
                      if n = 160 then g J.toIndex false 1 3 else False
                  else
                    if n < 162 then
                      if n = 161 then g J.toIndex false 2 3 else False
                    else
                      if n < 163 then
                        if n = 162 then g J.toIndex false 3 3 else False
                      else
                        if n = 163 then g J.toIndex false 4 3 else False
                else
                  if n < 167 then
                    if n < 165 then
                      if n = 164 then g J.toIndex false 5 3 else False
                    else
                      if n < 166 then
                        if n = 165 then g J.toIndex false 6 3 else False
                      else
                        if n = 166 then g J.toIndex false 7 3 else False
                  else
                    if n < 168 then
                      if n = 167 then g J.toIndex false 8 3 else False
                    else
                      if n < 169 then
                        if n = 168 then g J.toIndex false 9 3 else False
                      else
                        if n = 169 then g J.toIndex true 0 8 else False
              else
                if n < 176 then
                  if n < 173 then
                    if n < 171 then
                      if n = 170 then g J.toIndex false 1 8 else False
                    else
                      if n < 172 then
                        if n = 171 then g J.toIndex false 2 8 else False
                      else
                        if n = 172 then g J.toIndex false 3 8 else False
                  else
                    if n < 174 then
                      if n = 173 then g J.toIndex false 4 8 else False
                    else
                      if n < 175 then
                        if n = 174 then g J.toIndex false 5 8 else False
                      else
                        if n = 175 then g J.toIndex false 6 8 else False
                else
                  if n < 179 then
                    if n < 177 then
                      if n = 176 then g J.toIndex false 7 8 else False
                    else
                      if n < 178 then
                        if n = 177 then g J.toIndex false 8 8 else False
                      else
                        if n = 178 then g J.toIndex false 9 8 else False
                  else
                    if n < 180 then
                      if n = 179 then omitAt J.toIndex false 0 1 0 else False
                    else
                      if n < 181 then
                        if n = 180 then g J.toIndex true 1 0 else False
                      else
                        if n = 181 then g J.toIndex true 2 0 else False
      else
        if n < 273 then
          if n < 227 then
            if n < 204 then
              if n < 193 then
                if n < 187 then
                  if n < 184 then
                    if n < 183 then
                      if n = 182 then g J.toIndex true 3 0 else False
                    else
                      if n = 183 then g J.toIndex true 4 0 else False
                  else
                    if n < 185 then
                      if n = 184 then g J.toIndex true 5 0 else False
                    else
                      if n < 186 then
                        if n = 185 then g J.toIndex true 6 0 else False
                      else
                        if n = 186 then omitAt J.toIndex false 0 1 1 else False
                else
                  if n < 190 then
                    if n < 188 then
                      if n = 187 then g J.toIndex true 1 1 else False
                    else
                      if n < 189 then
                        if n = 188 then g J.toIndex true 2 1 else False
                      else
                        if n = 189 then g J.toIndex true 3 1 else False
                  else
                    if n < 191 then
                      if n = 190 then g J.toIndex true 4 1 else False
                    else
                      if n < 192 then
                        if n = 191 then g J.toIndex true 5 1 else False
                      else
                        if n = 192 then g J.toIndex true 6 1 else False
              else
                if n < 198 then
                  if n < 195 then
                    if n < 194 then
                      if n = 193 then omitAt J.toIndex false 0 1 2 else False
                    else
                      if n = 194 then g J.toIndex true 1 2 else False
                  else
                    if n < 196 then
                      if n = 195 then g J.toIndex true 2 2 else False
                    else
                      if n < 197 then
                        if n = 196 then g J.toIndex true 3 2 else False
                      else
                        if n = 197 then g J.toIndex true 4 2 else False
                else
                  if n < 201 then
                    if n < 199 then
                      if n = 198 then g J.toIndex true 5 2 else False
                    else
                      if n < 200 then
                        if n = 199 then g J.toIndex true 6 2 else False
                      else
                        if n = 200 then omitAt J.toIndex false 0 1 3 else False
                  else
                    if n < 202 then
                      if n = 201 then g J.toIndex true 1 3 else False
                    else
                      if n < 203 then
                        if n = 202 then g J.toIndex true 2 3 else False
                      else
                        if n = 203 then g J.toIndex true 3 3 else False
            else
              if n < 215 then
                if n < 209 then
                  if n < 206 then
                    if n < 205 then
                      if n = 204 then g J.toIndex true 4 3 else False
                    else
                      if n = 205 then g J.toIndex true 5 3 else False
                  else
                    if n < 207 then
                      if n = 206 then g J.toIndex true 6 3 else False
                    else
                      if n < 208 then
                        if n = 207 then omitAt J.toIndex false 0 1 8 else False
                      else
                        if n = 208 then g J.toIndex true 1 8 else False
                else
                  if n < 212 then
                    if n < 210 then
                      if n = 209 then g J.toIndex true 2 8 else False
                    else
                      if n < 211 then
                        if n = 210 then g J.toIndex true 3 8 else False
                      else
                        if n = 211 then g J.toIndex true 4 8 else False
                  else
                    if n < 213 then
                      if n = 212 then g J.toIndex true 5 8 else False
                    else
                      if n < 214 then
                        if n = 213 then g J.toIndex true 6 8 else False
                      else
                        if n = 214 then omitAt J.toIndex false 0 2 0 else False
              else
                if n < 221 then
                  if n < 218 then
                    if n < 216 then
                      if n = 215 then omitAt J.toIndex false 0 2 1 else False
                    else
                      if n < 217 then
                        if n = 216 then omitAt J.toIndex false 0 2 2 else False
                      else
                        if n = 217 then omitAt J.toIndex false 0 2 3 else False
                  else
                    if n < 219 then
                      if n = 218 then omitAt J.toIndex false 0 2 8 else False
                    else
                      if n < 220 then
                        if n = 219 then omitAt J.toIndex false 0 3 0 else False
                      else
                        if n = 220 then omitAt J.toIndex false 0 3 1 else False
                else
                  if n < 224 then
                    if n < 222 then
                      if n = 221 then omitAt J.toIndex false 0 3 2 else False
                    else
                      if n < 223 then
                        if n = 222 then omitAt J.toIndex false 0 3 3 else False
                      else
                        if n = 223 then omitAt J.toIndex false 0 3 8 else False
                  else
                    if n < 225 then
                      if n = 224 then omitAt J.toIndex false 0 4 0 else False
                    else
                      if n < 226 then
                        if n = 225 then omitAt J.toIndex false 0 4 1 else False
                      else
                        if n = 226 then omitAt J.toIndex false 0 4 2 else False
          else
            if n < 250 then
              if n < 238 then
                if n < 232 then
                  if n < 229 then
                    if n < 228 then
                      if n = 227 then omitAt J.toIndex false 0 4 3 else False
                    else
                      if n = 228 then omitAt J.toIndex false 0 4 8 else False
                  else
                    if n < 230 then
                      if n = 229 then omitAt J.toIndex false 0 5 0 else False
                    else
                      if n < 231 then
                        if n = 230 then omitAt J.toIndex false 0 5 1 else False
                      else
                        if n = 231 then omitAt J.toIndex false 0 5 2 else False
                else
                  if n < 235 then
                    if n < 233 then
                      if n = 232 then omitAt J.toIndex false 0 5 3 else False
                    else
                      if n < 234 then
                        if n = 233 then omitAt J.toIndex false 0 5 8 else False
                      else
                        if n = 234 then omitAt J.toIndex false 0 6 0 else False
                  else
                    if n < 236 then
                      if n = 235 then omitAt J.toIndex false 0 6 1 else False
                    else
                      if n < 237 then
                        if n = 236 then omitAt J.toIndex false 0 6 2 else False
                      else
                        if n = 237 then omitAt J.toIndex false 0 6 3 else False
              else
                if n < 244 then
                  if n < 241 then
                    if n < 239 then
                      if n = 238 then omitAt J.toIndex false 0 6 8 else False
                    else
                      if n < 240 then
                        if n = 239 then omitAt J.toIndex false 0 7 0 else False
                      else
                        if n = 240 then omitAt J.toIndex false 0 7 1 else False
                  else
                    if n < 242 then
                      if n = 241 then omitAt J.toIndex false 0 7 2 else False
                    else
                      if n < 243 then
                        if n = 242 then omitAt J.toIndex false 0 7 3 else False
                      else
                        if n = 243 then omitAt J.toIndex false 0 7 8 else False
                else
                  if n < 247 then
                    if n < 245 then
                      if n = 244 then omitAt J.toIndex false 0 8 0 else False
                    else
                      if n < 246 then
                        if n = 245 then omitAt J.toIndex false 0 8 1 else False
                      else
                        if n = 246 then omitAt J.toIndex false 0 8 2 else False
                  else
                    if n < 248 then
                      if n = 247 then omitAt J.toIndex false 0 8 3 else False
                    else
                      if n < 249 then
                        if n = 248 then omitAt J.toIndex false 0 8 8 else False
                      else
                        if n = 249 then omitAt J.toIndex false 0 9 0 else False
            else
              if n < 261 then
                if n < 255 then
                  if n < 252 then
                    if n < 251 then
                      if n = 250 then omitAt J.toIndex false 0 9 1 else False
                    else
                      if n = 251 then omitAt J.toIndex false 0 9 2 else False
                  else
                    if n < 253 then
                      if n = 252 then omitAt J.toIndex false 0 9 3 else False
                    else
                      if n < 254 then
                        if n = 253 then omitAt J.toIndex false 0 9 8 else False
                      else
                        if n = 254 then J.r false 1 = 0 else False
                else
                  if n < 258 then
                    if n < 256 then
                      if n = 255 then J.r false 1 = 1 else False
                    else
                      if n < 257 then
                        if n = 256 then J.r false 1 = 2 else False
                      else
                        if n = 257 then J.r false 1 = 3 else False
                  else
                    if n < 259 then
                      if n = 258 then J.r false 1 = 8 else False
                    else
                      if n < 260 then
                        if n = 259 then ph J.toIndex false 1 0 else False
                      else
                        if n = 260 then ph J.toIndex false 1 1 else False
              else
                if n < 267 then
                  if n < 264 then
                    if n < 262 then
                      if n = 261 then ph J.toIndex false 1 2 else False
                    else
                      if n < 263 then
                        if n = 262 then ph J.toIndex false 1 3 else False
                      else
                        if n = 263 then omitAt J.toIndex false 1 0 0 else False
                  else
                    if n < 265 then
                      if n = 264 then omitAt J.toIndex false 1 0 1 else False
                    else
                      if n < 266 then
                        if n = 265 then omitAt J.toIndex false 1 0 2 else False
                      else
                        if n = 266 then omitAt J.toIndex false 1 0 3 else False
                else
                  if n < 270 then
                    if n < 268 then
                      if n = 267 then omitAt J.toIndex false 1 0 8 else False
                    else
                      if n < 269 then
                        if n = 268 then omitAt J.toIndex false 1 2 0 else False
                      else
                        if n = 269 then omitAt J.toIndex false 1 2 1 else False
                  else
                    if n < 271 then
                      if n = 270 then omitAt J.toIndex false 1 2 2 else False
                    else
                      if n < 272 then
                        if n = 271 then omitAt J.toIndex false 1 2 3 else False
                      else
                        if n = 272 then omitAt J.toIndex false 1 2 8 else False
        else
          if n < 318 then
            if n < 295 then
              if n < 284 then
                if n < 278 then
                  if n < 275 then
                    if n < 274 then
                      if n = 273 then omitAt J.toIndex false 1 3 0 else False
                    else
                      if n = 274 then omitAt J.toIndex false 1 3 1 else False
                  else
                    if n < 276 then
                      if n = 275 then omitAt J.toIndex false 1 3 2 else False
                    else
                      if n < 277 then
                        if n = 276 then omitAt J.toIndex false 1 3 3 else False
                      else
                        if n = 277 then omitAt J.toIndex false 1 3 8 else False
                else
                  if n < 281 then
                    if n < 279 then
                      if n = 278 then omitAt J.toIndex false 1 4 0 else False
                    else
                      if n < 280 then
                        if n = 279 then omitAt J.toIndex false 1 4 1 else False
                      else
                        if n = 280 then omitAt J.toIndex false 1 4 2 else False
                  else
                    if n < 282 then
                      if n = 281 then omitAt J.toIndex false 1 4 3 else False
                    else
                      if n < 283 then
                        if n = 282 then omitAt J.toIndex false 1 4 8 else False
                      else
                        if n = 283 then omitAt J.toIndex false 1 5 0 else False
              else
                if n < 289 then
                  if n < 286 then
                    if n < 285 then
                      if n = 284 then omitAt J.toIndex false 1 5 1 else False
                    else
                      if n = 285 then omitAt J.toIndex false 1 5 2 else False
                  else
                    if n < 287 then
                      if n = 286 then omitAt J.toIndex false 1 5 3 else False
                    else
                      if n < 288 then
                        if n = 287 then omitAt J.toIndex false 1 5 8 else False
                      else
                        if n = 288 then omitAt J.toIndex false 1 6 0 else False
                else
                  if n < 292 then
                    if n < 290 then
                      if n = 289 then omitAt J.toIndex false 1 6 1 else False
                    else
                      if n < 291 then
                        if n = 290 then omitAt J.toIndex false 1 6 2 else False
                      else
                        if n = 291 then omitAt J.toIndex false 1 6 3 else False
                  else
                    if n < 293 then
                      if n = 292 then omitAt J.toIndex false 1 6 8 else False
                    else
                      if n < 294 then
                        if n = 293 then omitAt J.toIndex false 1 7 0 else False
                      else
                        if n = 294 then omitAt J.toIndex false 1 7 1 else False
            else
              if n < 306 then
                if n < 300 then
                  if n < 297 then
                    if n < 296 then
                      if n = 295 then omitAt J.toIndex false 1 7 2 else False
                    else
                      if n = 296 then omitAt J.toIndex false 1 7 3 else False
                  else
                    if n < 298 then
                      if n = 297 then omitAt J.toIndex false 1 7 8 else False
                    else
                      if n < 299 then
                        if n = 298 then omitAt J.toIndex false 1 8 0 else False
                      else
                        if n = 299 then omitAt J.toIndex false 1 8 1 else False
                else
                  if n < 303 then
                    if n < 301 then
                      if n = 300 then omitAt J.toIndex false 1 8 2 else False
                    else
                      if n < 302 then
                        if n = 301 then omitAt J.toIndex false 1 8 3 else False
                      else
                        if n = 302 then omitAt J.toIndex false 1 8 8 else False
                  else
                    if n < 304 then
                      if n = 303 then omitAt J.toIndex false 1 9 0 else False
                    else
                      if n < 305 then
                        if n = 304 then omitAt J.toIndex false 1 9 1 else False
                      else
                        if n = 305 then omitAt J.toIndex false 1 9 2 else False
              else
                if n < 312 then
                  if n < 309 then
                    if n < 307 then
                      if n = 306 then omitAt J.toIndex false 1 9 3 else False
                    else
                      if n < 308 then
                        if n = 307 then omitAt J.toIndex false 1 9 8 else False
                      else
                        if n = 308 then J.r false 2 = 0 else False
                  else
                    if n < 310 then
                      if n = 309 then J.r false 2 = 1 else False
                    else
                      if n < 311 then
                        if n = 310 then J.r false 2 = 2 else False
                      else
                        if n = 311 then J.r false 2 = 3 else False
                else
                  if n < 315 then
                    if n < 313 then
                      if n = 312 then J.r false 2 = 8 else False
                    else
                      if n < 314 then
                        if n = 313 then ph J.toIndex false 2 0 else False
                      else
                        if n = 314 then ph J.toIndex false 2 1 else False
                  else
                    if n < 316 then
                      if n = 315 then ph J.toIndex false 2 2 else False
                    else
                      if n < 317 then
                        if n = 316 then ph J.toIndex false 2 3 else False
                      else
                        if n = 317 then omitAt J.toIndex false 2 0 0 else False
          else
            if n < 341 then
              if n < 329 then
                if n < 323 then
                  if n < 320 then
                    if n < 319 then
                      if n = 318 then omitAt J.toIndex false 2 0 1 else False
                    else
                      if n = 319 then omitAt J.toIndex false 2 0 2 else False
                  else
                    if n < 321 then
                      if n = 320 then omitAt J.toIndex false 2 0 3 else False
                    else
                      if n < 322 then
                        if n = 321 then omitAt J.toIndex false 2 0 8 else False
                      else
                        if n = 322 then omitAt J.toIndex false 2 1 0 else False
                else
                  if n < 326 then
                    if n < 324 then
                      if n = 323 then omitAt J.toIndex false 2 1 1 else False
                    else
                      if n < 325 then
                        if n = 324 then omitAt J.toIndex false 2 1 2 else False
                      else
                        if n = 325 then omitAt J.toIndex false 2 1 3 else False
                  else
                    if n < 327 then
                      if n = 326 then omitAt J.toIndex false 2 1 8 else False
                    else
                      if n < 328 then
                        if n = 327 then omitAt J.toIndex false 2 3 0 else False
                      else
                        if n = 328 then omitAt J.toIndex false 2 3 1 else False
              else
                if n < 335 then
                  if n < 332 then
                    if n < 330 then
                      if n = 329 then omitAt J.toIndex false 2 3 2 else False
                    else
                      if n < 331 then
                        if n = 330 then omitAt J.toIndex false 2 3 3 else False
                      else
                        if n = 331 then omitAt J.toIndex false 2 3 8 else False
                  else
                    if n < 333 then
                      if n = 332 then omitAt J.toIndex false 2 4 0 else False
                    else
                      if n < 334 then
                        if n = 333 then omitAt J.toIndex false 2 4 1 else False
                      else
                        if n = 334 then omitAt J.toIndex false 2 4 2 else False
                else
                  if n < 338 then
                    if n < 336 then
                      if n = 335 then omitAt J.toIndex false 2 4 3 else False
                    else
                      if n < 337 then
                        if n = 336 then omitAt J.toIndex false 2 4 8 else False
                      else
                        if n = 337 then omitAt J.toIndex false 2 5 0 else False
                  else
                    if n < 339 then
                      if n = 338 then omitAt J.toIndex false 2 5 1 else False
                    else
                      if n < 340 then
                        if n = 339 then omitAt J.toIndex false 2 5 2 else False
                      else
                        if n = 340 then omitAt J.toIndex false 2 5 3 else False
            else
              if n < 352 then
                if n < 346 then
                  if n < 343 then
                    if n < 342 then
                      if n = 341 then omitAt J.toIndex false 2 5 8 else False
                    else
                      if n = 342 then omitAt J.toIndex false 2 6 0 else False
                  else
                    if n < 344 then
                      if n = 343 then omitAt J.toIndex false 2 6 1 else False
                    else
                      if n < 345 then
                        if n = 344 then omitAt J.toIndex false 2 6 2 else False
                      else
                        if n = 345 then omitAt J.toIndex false 2 6 3 else False
                else
                  if n < 349 then
                    if n < 347 then
                      if n = 346 then omitAt J.toIndex false 2 6 8 else False
                    else
                      if n < 348 then
                        if n = 347 then omitAt J.toIndex false 2 7 0 else False
                      else
                        if n = 348 then omitAt J.toIndex false 2 7 1 else False
                  else
                    if n < 350 then
                      if n = 349 then omitAt J.toIndex false 2 7 2 else False
                    else
                      if n < 351 then
                        if n = 350 then omitAt J.toIndex false 2 7 3 else False
                      else
                        if n = 351 then omitAt J.toIndex false 2 7 8 else False
              else
                if n < 358 then
                  if n < 355 then
                    if n < 353 then
                      if n = 352 then omitAt J.toIndex false 2 8 0 else False
                    else
                      if n < 354 then
                        if n = 353 then omitAt J.toIndex false 2 8 1 else False
                      else
                        if n = 354 then omitAt J.toIndex false 2 8 2 else False
                  else
                    if n < 356 then
                      if n = 355 then omitAt J.toIndex false 2 8 3 else False
                    else
                      if n < 357 then
                        if n = 356 then omitAt J.toIndex false 2 8 8 else False
                      else
                        if n = 357 then omitAt J.toIndex false 2 9 0 else False
                else
                  if n < 361 then
                    if n < 359 then
                      if n = 358 then omitAt J.toIndex false 2 9 1 else False
                    else
                      if n < 360 then
                        if n = 359 then omitAt J.toIndex false 2 9 2 else False
                      else
                        if n = 360 then omitAt J.toIndex false 2 9 3 else False
                  else
                    if n < 362 then
                      if n = 361 then omitAt J.toIndex false 2 9 8 else False
                    else
                      if n < 363 then
                        if n = 362 then J.r false 3 = 0 else False
                      else
                        if n = 363 then J.r false 3 = 1 else False
    else
      if n < 545 then
        if n < 454 then
          if n < 409 then
            if n < 386 then
              if n < 375 then
                if n < 369 then
                  if n < 366 then
                    if n < 365 then
                      if n = 364 then J.r false 3 = 2 else False
                    else
                      if n = 365 then J.r false 3 = 3 else False
                  else
                    if n < 367 then
                      if n = 366 then J.r false 3 = 8 else False
                    else
                      if n < 368 then
                        if n = 367 then ph J.toIndex false 3 0 else False
                      else
                        if n = 368 then ph J.toIndex false 3 1 else False
                else
                  if n < 372 then
                    if n < 370 then
                      if n = 369 then ph J.toIndex false 3 2 else False
                    else
                      if n < 371 then
                        if n = 370 then ph J.toIndex false 3 3 else False
                      else
                        if n = 371 then omitAt J.toIndex false 3 0 0 else False
                  else
                    if n < 373 then
                      if n = 372 then omitAt J.toIndex false 3 0 1 else False
                    else
                      if n < 374 then
                        if n = 373 then omitAt J.toIndex false 3 0 2 else False
                      else
                        if n = 374 then omitAt J.toIndex false 3 0 3 else False
              else
                if n < 380 then
                  if n < 377 then
                    if n < 376 then
                      if n = 375 then omitAt J.toIndex false 3 0 8 else False
                    else
                      if n = 376 then omitAt J.toIndex false 3 1 0 else False
                  else
                    if n < 378 then
                      if n = 377 then omitAt J.toIndex false 3 1 1 else False
                    else
                      if n < 379 then
                        if n = 378 then omitAt J.toIndex false 3 1 2 else False
                      else
                        if n = 379 then omitAt J.toIndex false 3 1 3 else False
                else
                  if n < 383 then
                    if n < 381 then
                      if n = 380 then omitAt J.toIndex false 3 1 8 else False
                    else
                      if n < 382 then
                        if n = 381 then omitAt J.toIndex false 3 2 0 else False
                      else
                        if n = 382 then omitAt J.toIndex false 3 2 1 else False
                  else
                    if n < 384 then
                      if n = 383 then omitAt J.toIndex false 3 2 2 else False
                    else
                      if n < 385 then
                        if n = 384 then omitAt J.toIndex false 3 2 3 else False
                      else
                        if n = 385 then omitAt J.toIndex false 3 2 8 else False
            else
              if n < 397 then
                if n < 391 then
                  if n < 388 then
                    if n < 387 then
                      if n = 386 then omitAt J.toIndex false 3 4 0 else False
                    else
                      if n = 387 then omitAt J.toIndex false 3 4 1 else False
                  else
                    if n < 389 then
                      if n = 388 then omitAt J.toIndex false 3 4 2 else False
                    else
                      if n < 390 then
                        if n = 389 then omitAt J.toIndex false 3 4 3 else False
                      else
                        if n = 390 then omitAt J.toIndex false 3 4 8 else False
                else
                  if n < 394 then
                    if n < 392 then
                      if n = 391 then omitAt J.toIndex false 3 5 0 else False
                    else
                      if n < 393 then
                        if n = 392 then omitAt J.toIndex false 3 5 1 else False
                      else
                        if n = 393 then omitAt J.toIndex false 3 5 2 else False
                  else
                    if n < 395 then
                      if n = 394 then omitAt J.toIndex false 3 5 3 else False
                    else
                      if n < 396 then
                        if n = 395 then omitAt J.toIndex false 3 5 8 else False
                      else
                        if n = 396 then omitAt J.toIndex false 3 6 0 else False
              else
                if n < 403 then
                  if n < 400 then
                    if n < 398 then
                      if n = 397 then omitAt J.toIndex false 3 6 1 else False
                    else
                      if n < 399 then
                        if n = 398 then omitAt J.toIndex false 3 6 2 else False
                      else
                        if n = 399 then omitAt J.toIndex false 3 6 3 else False
                  else
                    if n < 401 then
                      if n = 400 then omitAt J.toIndex false 3 6 8 else False
                    else
                      if n < 402 then
                        if n = 401 then omitAt J.toIndex false 3 7 0 else False
                      else
                        if n = 402 then omitAt J.toIndex false 3 7 1 else False
                else
                  if n < 406 then
                    if n < 404 then
                      if n = 403 then omitAt J.toIndex false 3 7 2 else False
                    else
                      if n < 405 then
                        if n = 404 then omitAt J.toIndex false 3 7 3 else False
                      else
                        if n = 405 then omitAt J.toIndex false 3 7 8 else False
                  else
                    if n < 407 then
                      if n = 406 then omitAt J.toIndex false 3 8 0 else False
                    else
                      if n < 408 then
                        if n = 407 then omitAt J.toIndex false 3 8 1 else False
                      else
                        if n = 408 then omitAt J.toIndex false 3 8 2 else False
          else
            if n < 431 then
              if n < 420 then
                if n < 414 then
                  if n < 411 then
                    if n < 410 then
                      if n = 409 then omitAt J.toIndex false 3 8 3 else False
                    else
                      if n = 410 then omitAt J.toIndex false 3 8 8 else False
                  else
                    if n < 412 then
                      if n = 411 then omitAt J.toIndex false 3 9 0 else False
                    else
                      if n < 413 then
                        if n = 412 then omitAt J.toIndex false 3 9 1 else False
                      else
                        if n = 413 then omitAt J.toIndex false 3 9 2 else False
                else
                  if n < 417 then
                    if n < 415 then
                      if n = 414 then omitAt J.toIndex false 3 9 3 else False
                    else
                      if n < 416 then
                        if n = 415 then omitAt J.toIndex false 3 9 8 else False
                      else
                        if n = 416 then J.r false 4 = 0 else False
                  else
                    if n < 418 then
                      if n = 417 then J.r false 4 = 1 else False
                    else
                      if n < 419 then
                        if n = 418 then J.r false 4 = 2 else False
                      else
                        if n = 419 then J.r false 4 = 3 else False
              else
                if n < 425 then
                  if n < 422 then
                    if n < 421 then
                      if n = 420 then J.r false 4 = 8 else False
                    else
                      if n = 421 then ph J.toIndex false 4 0 else False
                  else
                    if n < 423 then
                      if n = 422 then ph J.toIndex false 4 1 else False
                    else
                      if n < 424 then
                        if n = 423 then ph J.toIndex false 4 2 else False
                      else
                        if n = 424 then ph J.toIndex false 4 3 else False
                else
                  if n < 428 then
                    if n < 426 then
                      if n = 425 then omitAt J.toIndex false 4 0 0 else False
                    else
                      if n < 427 then
                        if n = 426 then omitAt J.toIndex false 4 0 1 else False
                      else
                        if n = 427 then omitAt J.toIndex false 4 0 2 else False
                  else
                    if n < 429 then
                      if n = 428 then omitAt J.toIndex false 4 0 3 else False
                    else
                      if n < 430 then
                        if n = 429 then omitAt J.toIndex false 4 0 8 else False
                      else
                        if n = 430 then omitAt J.toIndex false 4 1 0 else False
            else
              if n < 442 then
                if n < 436 then
                  if n < 433 then
                    if n < 432 then
                      if n = 431 then omitAt J.toIndex false 4 1 1 else False
                    else
                      if n = 432 then omitAt J.toIndex false 4 1 2 else False
                  else
                    if n < 434 then
                      if n = 433 then omitAt J.toIndex false 4 1 3 else False
                    else
                      if n < 435 then
                        if n = 434 then omitAt J.toIndex false 4 1 8 else False
                      else
                        if n = 435 then omitAt J.toIndex false 4 2 0 else False
                else
                  if n < 439 then
                    if n < 437 then
                      if n = 436 then omitAt J.toIndex false 4 2 1 else False
                    else
                      if n < 438 then
                        if n = 437 then omitAt J.toIndex false 4 2 2 else False
                      else
                        if n = 438 then omitAt J.toIndex false 4 2 3 else False
                  else
                    if n < 440 then
                      if n = 439 then omitAt J.toIndex false 4 2 8 else False
                    else
                      if n < 441 then
                        if n = 440 then omitAt J.toIndex false 4 3 0 else False
                      else
                        if n = 441 then omitAt J.toIndex false 4 3 1 else False
              else
                if n < 448 then
                  if n < 445 then
                    if n < 443 then
                      if n = 442 then omitAt J.toIndex false 4 3 2 else False
                    else
                      if n < 444 then
                        if n = 443 then omitAt J.toIndex false 4 3 3 else False
                      else
                        if n = 444 then omitAt J.toIndex false 4 3 8 else False
                  else
                    if n < 446 then
                      if n = 445 then omitAt J.toIndex false 4 5 0 else False
                    else
                      if n < 447 then
                        if n = 446 then omitAt J.toIndex false 4 5 1 else False
                      else
                        if n = 447 then omitAt J.toIndex false 4 5 2 else False
                else
                  if n < 451 then
                    if n < 449 then
                      if n = 448 then omitAt J.toIndex false 4 5 3 else False
                    else
                      if n < 450 then
                        if n = 449 then omitAt J.toIndex false 4 5 8 else False
                      else
                        if n = 450 then omitAt J.toIndex false 4 6 0 else False
                  else
                    if n < 452 then
                      if n = 451 then omitAt J.toIndex false 4 6 1 else False
                    else
                      if n < 453 then
                        if n = 452 then omitAt J.toIndex false 4 6 2 else False
                      else
                        if n = 453 then omitAt J.toIndex false 4 6 3 else False
        else
          if n < 499 then
            if n < 476 then
              if n < 465 then
                if n < 459 then
                  if n < 456 then
                    if n < 455 then
                      if n = 454 then omitAt J.toIndex false 4 6 8 else False
                    else
                      if n = 455 then omitAt J.toIndex false 4 7 0 else False
                  else
                    if n < 457 then
                      if n = 456 then omitAt J.toIndex false 4 7 1 else False
                    else
                      if n < 458 then
                        if n = 457 then omitAt J.toIndex false 4 7 2 else False
                      else
                        if n = 458 then omitAt J.toIndex false 4 7 3 else False
                else
                  if n < 462 then
                    if n < 460 then
                      if n = 459 then omitAt J.toIndex false 4 7 8 else False
                    else
                      if n < 461 then
                        if n = 460 then omitAt J.toIndex false 4 8 0 else False
                      else
                        if n = 461 then omitAt J.toIndex false 4 8 1 else False
                  else
                    if n < 463 then
                      if n = 462 then omitAt J.toIndex false 4 8 2 else False
                    else
                      if n < 464 then
                        if n = 463 then omitAt J.toIndex false 4 8 3 else False
                      else
                        if n = 464 then omitAt J.toIndex false 4 8 8 else False
              else
                if n < 470 then
                  if n < 467 then
                    if n < 466 then
                      if n = 465 then omitAt J.toIndex false 4 9 0 else False
                    else
                      if n = 466 then omitAt J.toIndex false 4 9 1 else False
                  else
                    if n < 468 then
                      if n = 467 then omitAt J.toIndex false 4 9 2 else False
                    else
                      if n < 469 then
                        if n = 468 then omitAt J.toIndex false 4 9 3 else False
                      else
                        if n = 469 then omitAt J.toIndex false 4 9 8 else False
                else
                  if n < 473 then
                    if n < 471 then
                      if n = 470 then J.r false 5 = 0 else False
                    else
                      if n < 472 then
                        if n = 471 then J.r false 5 = 1 else False
                      else
                        if n = 472 then J.r false 5 = 2 else False
                  else
                    if n < 474 then
                      if n = 473 then J.r false 5 = 3 else False
                    else
                      if n < 475 then
                        if n = 474 then J.r false 5 = 8 else False
                      else
                        if n = 475 then ph J.toIndex false 5 0 else False
            else
              if n < 487 then
                if n < 481 then
                  if n < 478 then
                    if n < 477 then
                      if n = 476 then ph J.toIndex false 5 1 else False
                    else
                      if n = 477 then ph J.toIndex false 5 2 else False
                  else
                    if n < 479 then
                      if n = 478 then ph J.toIndex false 5 3 else False
                    else
                      if n < 480 then
                        if n = 479 then omitAt J.toIndex false 5 0 0 else False
                      else
                        if n = 480 then omitAt J.toIndex false 5 0 1 else False
                else
                  if n < 484 then
                    if n < 482 then
                      if n = 481 then omitAt J.toIndex false 5 0 2 else False
                    else
                      if n < 483 then
                        if n = 482 then omitAt J.toIndex false 5 0 3 else False
                      else
                        if n = 483 then omitAt J.toIndex false 5 0 8 else False
                  else
                    if n < 485 then
                      if n = 484 then omitAt J.toIndex false 5 1 0 else False
                    else
                      if n < 486 then
                        if n = 485 then omitAt J.toIndex false 5 1 1 else False
                      else
                        if n = 486 then omitAt J.toIndex false 5 1 2 else False
              else
                if n < 493 then
                  if n < 490 then
                    if n < 488 then
                      if n = 487 then omitAt J.toIndex false 5 1 3 else False
                    else
                      if n < 489 then
                        if n = 488 then omitAt J.toIndex false 5 1 8 else False
                      else
                        if n = 489 then omitAt J.toIndex false 5 2 0 else False
                  else
                    if n < 491 then
                      if n = 490 then omitAt J.toIndex false 5 2 1 else False
                    else
                      if n < 492 then
                        if n = 491 then omitAt J.toIndex false 5 2 2 else False
                      else
                        if n = 492 then omitAt J.toIndex false 5 2 3 else False
                else
                  if n < 496 then
                    if n < 494 then
                      if n = 493 then omitAt J.toIndex false 5 2 8 else False
                    else
                      if n < 495 then
                        if n = 494 then omitAt J.toIndex false 5 3 0 else False
                      else
                        if n = 495 then omitAt J.toIndex false 5 3 1 else False
                  else
                    if n < 497 then
                      if n = 496 then omitAt J.toIndex false 5 3 2 else False
                    else
                      if n < 498 then
                        if n = 497 then omitAt J.toIndex false 5 3 3 else False
                      else
                        if n = 498 then omitAt J.toIndex false 5 3 8 else False
          else
            if n < 522 then
              if n < 510 then
                if n < 504 then
                  if n < 501 then
                    if n < 500 then
                      if n = 499 then omitAt J.toIndex false 5 4 0 else False
                    else
                      if n = 500 then omitAt J.toIndex false 5 4 1 else False
                  else
                    if n < 502 then
                      if n = 501 then omitAt J.toIndex false 5 4 2 else False
                    else
                      if n < 503 then
                        if n = 502 then omitAt J.toIndex false 5 4 3 else False
                      else
                        if n = 503 then omitAt J.toIndex false 5 4 8 else False
                else
                  if n < 507 then
                    if n < 505 then
                      if n = 504 then omitAt J.toIndex false 5 6 0 else False
                    else
                      if n < 506 then
                        if n = 505 then omitAt J.toIndex false 5 6 1 else False
                      else
                        if n = 506 then omitAt J.toIndex false 5 6 2 else False
                  else
                    if n < 508 then
                      if n = 507 then omitAt J.toIndex false 5 6 3 else False
                    else
                      if n < 509 then
                        if n = 508 then omitAt J.toIndex false 5 6 8 else False
                      else
                        if n = 509 then omitAt J.toIndex false 5 7 0 else False
              else
                if n < 516 then
                  if n < 513 then
                    if n < 511 then
                      if n = 510 then omitAt J.toIndex false 5 7 1 else False
                    else
                      if n < 512 then
                        if n = 511 then omitAt J.toIndex false 5 7 2 else False
                      else
                        if n = 512 then omitAt J.toIndex false 5 7 3 else False
                  else
                    if n < 514 then
                      if n = 513 then omitAt J.toIndex false 5 7 8 else False
                    else
                      if n < 515 then
                        if n = 514 then omitAt J.toIndex false 5 8 0 else False
                      else
                        if n = 515 then omitAt J.toIndex false 5 8 1 else False
                else
                  if n < 519 then
                    if n < 517 then
                      if n = 516 then omitAt J.toIndex false 5 8 2 else False
                    else
                      if n < 518 then
                        if n = 517 then omitAt J.toIndex false 5 8 3 else False
                      else
                        if n = 518 then omitAt J.toIndex false 5 8 8 else False
                  else
                    if n < 520 then
                      if n = 519 then omitAt J.toIndex false 5 9 0 else False
                    else
                      if n < 521 then
                        if n = 520 then omitAt J.toIndex false 5 9 1 else False
                      else
                        if n = 521 then omitAt J.toIndex false 5 9 2 else False
            else
              if n < 533 then
                if n < 527 then
                  if n < 524 then
                    if n < 523 then
                      if n = 522 then omitAt J.toIndex false 5 9 3 else False
                    else
                      if n = 523 then omitAt J.toIndex false 5 9 8 else False
                  else
                    if n < 525 then
                      if n = 524 then J.r false 6 = 0 else False
                    else
                      if n < 526 then
                        if n = 525 then J.r false 6 = 1 else False
                      else
                        if n = 526 then J.r false 6 = 2 else False
                else
                  if n < 530 then
                    if n < 528 then
                      if n = 527 then J.r false 6 = 3 else False
                    else
                      if n < 529 then
                        if n = 528 then J.r false 6 = 8 else False
                      else
                        if n = 529 then ph J.toIndex false 6 0 else False
                  else
                    if n < 531 then
                      if n = 530 then ph J.toIndex false 6 1 else False
                    else
                      if n < 532 then
                        if n = 531 then ph J.toIndex false 6 2 else False
                      else
                        if n = 532 then ph J.toIndex false 6 3 else False
              else
                if n < 539 then
                  if n < 536 then
                    if n < 534 then
                      if n = 533 then targeted J.toIndex false 6 0 0 else False
                    else
                      if n < 535 then
                        if n = 534 then targeted J.toIndex false 6 0 1 else False
                      else
                        if n = 535 then targeted J.toIndex false 6 0 2 else False
                  else
                    if n < 537 then
                      if n = 536 then targeted J.toIndex false 6 0 3 else False
                    else
                      if n < 538 then
                        if n = 537 then targeted J.toIndex false 6 0 8 else False
                      else
                        if n = 538 then g J.toIndex true 0 4 else False
                else
                  if n < 542 then
                    if n < 540 then
                      if n = 539 then targeted J.toIndex false 6 1 0 else False
                    else
                      if n < 541 then
                        if n = 540 then targeted J.toIndex false 6 1 1 else False
                      else
                        if n = 541 then targeted J.toIndex false 6 1 2 else False
                  else
                    if n < 543 then
                      if n = 542 then targeted J.toIndex false 6 1 3 else False
                    else
                      if n < 544 then
                        if n = 543 then targeted J.toIndex false 6 1 8 else False
                      else
                        if n = 544 then g J.toIndex true 1 4 else False
      else
        if n < 636 then
          if n < 590 then
            if n < 567 then
              if n < 556 then
                if n < 550 then
                  if n < 547 then
                    if n < 546 then
                      if n = 545 then targeted J.toIndex false 6 2 0 else False
                    else
                      if n = 546 then targeted J.toIndex false 6 2 1 else False
                  else
                    if n < 548 then
                      if n = 547 then targeted J.toIndex false 6 2 2 else False
                    else
                      if n < 549 then
                        if n = 548 then targeted J.toIndex false 6 2 3 else False
                      else
                        if n = 549 then targeted J.toIndex false 6 2 8 else False
                else
                  if n < 553 then
                    if n < 551 then
                      if n = 550 then g J.toIndex true 2 4 else False
                    else
                      if n < 552 then
                        if n = 551 then targeted J.toIndex false 6 3 0 else False
                      else
                        if n = 552 then targeted J.toIndex false 6 3 1 else False
                  else
                    if n < 554 then
                      if n = 553 then targeted J.toIndex false 6 3 2 else False
                    else
                      if n < 555 then
                        if n = 554 then targeted J.toIndex false 6 3 3 else False
                      else
                        if n = 555 then targeted J.toIndex false 6 3 8 else False
              else
                if n < 561 then
                  if n < 558 then
                    if n < 557 then
                      if n = 556 then g J.toIndex true 3 4 else False
                    else
                      if n = 557 then targeted J.toIndex false 6 4 0 else False
                  else
                    if n < 559 then
                      if n = 558 then targeted J.toIndex false 6 4 1 else False
                    else
                      if n < 560 then
                        if n = 559 then targeted J.toIndex false 6 4 2 else False
                      else
                        if n = 560 then targeted J.toIndex false 6 4 3 else False
                else
                  if n < 564 then
                    if n < 562 then
                      if n = 561 then targeted J.toIndex false 6 4 8 else False
                    else
                      if n < 563 then
                        if n = 562 then g J.toIndex true 4 4 else False
                      else
                        if n = 563 then targeted J.toIndex false 6 5 0 else False
                  else
                    if n < 565 then
                      if n = 564 then targeted J.toIndex false 6 5 1 else False
                    else
                      if n < 566 then
                        if n = 565 then targeted J.toIndex false 6 5 2 else False
                      else
                        if n = 566 then targeted J.toIndex false 6 5 3 else False
            else
              if n < 578 then
                if n < 572 then
                  if n < 569 then
                    if n < 568 then
                      if n = 567 then targeted J.toIndex false 6 5 8 else False
                    else
                      if n = 568 then g J.toIndex true 5 4 else False
                  else
                    if n < 570 then
                      if n = 569 then targeted J.toIndex false 6 6 0 else False
                    else
                      if n < 571 then
                        if n = 570 then targeted J.toIndex false 6 6 1 else False
                      else
                        if n = 571 then targeted J.toIndex false 6 6 2 else False
                else
                  if n < 575 then
                    if n < 573 then
                      if n = 572 then targeted J.toIndex false 6 6 3 else False
                    else
                      if n < 574 then
                        if n = 573 then targeted J.toIndex false 6 6 8 else False
                      else
                        if n = 574 then g J.toIndex true 6 4 else False
                  else
                    if n < 576 then
                      if n = 575 then own J.toIndex false 6 0 else False
                    else
                      if n < 577 then
                        if n = 576 then omitAt J.toIndex false 6 0 0 else False
                      else
                        if n = 577 then omitAt J.toIndex false 6 0 1 else False
              else
                if n < 584 then
                  if n < 581 then
                    if n < 579 then
                      if n = 578 then omitAt J.toIndex false 6 0 2 else False
                    else
                      if n < 580 then
                        if n = 579 then omitAt J.toIndex false 6 0 3 else False
                      else
                        if n = 580 then omitAt J.toIndex false 6 0 8 else False
                  else
                    if n < 582 then
                      if n = 581 then own J.toIndex false 6 1 else False
                    else
                      if n < 583 then
                        if n = 582 then omitAt J.toIndex false 6 1 0 else False
                      else
                        if n = 583 then omitAt J.toIndex false 6 1 1 else False
                else
                  if n < 587 then
                    if n < 585 then
                      if n = 584 then omitAt J.toIndex false 6 1 2 else False
                    else
                      if n < 586 then
                        if n = 585 then omitAt J.toIndex false 6 1 3 else False
                      else
                        if n = 586 then omitAt J.toIndex false 6 1 8 else False
                  else
                    if n < 588 then
                      if n = 587 then own J.toIndex false 6 2 else False
                    else
                      if n < 589 then
                        if n = 588 then omitAt J.toIndex false 6 2 0 else False
                      else
                        if n = 589 then omitAt J.toIndex false 6 2 1 else False
          else
            if n < 613 then
              if n < 601 then
                if n < 595 then
                  if n < 592 then
                    if n < 591 then
                      if n = 590 then omitAt J.toIndex false 6 2 2 else False
                    else
                      if n = 591 then omitAt J.toIndex false 6 2 3 else False
                  else
                    if n < 593 then
                      if n = 592 then omitAt J.toIndex false 6 2 8 else False
                    else
                      if n < 594 then
                        if n = 593 then own J.toIndex false 6 3 else False
                      else
                        if n = 594 then omitAt J.toIndex false 6 3 0 else False
                else
                  if n < 598 then
                    if n < 596 then
                      if n = 595 then omitAt J.toIndex false 6 3 1 else False
                    else
                      if n < 597 then
                        if n = 596 then omitAt J.toIndex false 6 3 2 else False
                      else
                        if n = 597 then omitAt J.toIndex false 6 3 3 else False
                  else
                    if n < 599 then
                      if n = 598 then omitAt J.toIndex false 6 3 8 else False
                    else
                      if n < 600 then
                        if n = 599 then own J.toIndex false 6 4 else False
                      else
                        if n = 600 then omitAt J.toIndex false 6 4 0 else False
              else
                if n < 607 then
                  if n < 604 then
                    if n < 602 then
                      if n = 601 then omitAt J.toIndex false 6 4 1 else False
                    else
                      if n < 603 then
                        if n = 602 then omitAt J.toIndex false 6 4 2 else False
                      else
                        if n = 603 then omitAt J.toIndex false 6 4 3 else False
                  else
                    if n < 605 then
                      if n = 604 then omitAt J.toIndex false 6 4 8 else False
                    else
                      if n < 606 then
                        if n = 605 then own J.toIndex false 6 5 else False
                      else
                        if n = 606 then omitAt J.toIndex false 6 5 0 else False
                else
                  if n < 610 then
                    if n < 608 then
                      if n = 607 then omitAt J.toIndex false 6 5 1 else False
                    else
                      if n < 609 then
                        if n = 608 then omitAt J.toIndex false 6 5 2 else False
                      else
                        if n = 609 then omitAt J.toIndex false 6 5 3 else False
                  else
                    if n < 611 then
                      if n = 610 then omitAt J.toIndex false 6 5 8 else False
                    else
                      if n < 612 then
                        if n = 611 then own J.toIndex false 6 7 else False
                      else
                        if n = 612 then omitAt J.toIndex false 6 7 0 else False
            else
              if n < 624 then
                if n < 618 then
                  if n < 615 then
                    if n < 614 then
                      if n = 613 then omitAt J.toIndex false 6 7 1 else False
                    else
                      if n = 614 then omitAt J.toIndex false 6 7 2 else False
                  else
                    if n < 616 then
                      if n = 615 then omitAt J.toIndex false 6 7 3 else False
                    else
                      if n < 617 then
                        if n = 616 then omitAt J.toIndex false 6 7 8 else False
                      else
                        if n = 617 then own J.toIndex false 6 8 else False
                else
                  if n < 621 then
                    if n < 619 then
                      if n = 618 then omitAt J.toIndex false 6 8 0 else False
                    else
                      if n < 620 then
                        if n = 619 then omitAt J.toIndex false 6 8 1 else False
                      else
                        if n = 620 then omitAt J.toIndex false 6 8 2 else False
                  else
                    if n < 622 then
                      if n = 621 then omitAt J.toIndex false 6 8 3 else False
                    else
                      if n < 623 then
                        if n = 622 then omitAt J.toIndex false 6 8 8 else False
                      else
                        if n = 623 then own J.toIndex false 6 9 else False
              else
                if n < 630 then
                  if n < 627 then
                    if n < 625 then
                      if n = 624 then omitAt J.toIndex false 6 9 0 else False
                    else
                      if n < 626 then
                        if n = 625 then omitAt J.toIndex false 6 9 1 else False
                      else
                        if n = 626 then omitAt J.toIndex false 6 9 2 else False
                  else
                    if n < 628 then
                      if n = 627 then omitAt J.toIndex false 6 9 3 else False
                    else
                      if n < 629 then
                        if n = 628 then omitAt J.toIndex false 6 9 8 else False
                      else
                        if n = 629 then J.r false 7 = 0 else False
                else
                  if n < 633 then
                    if n < 631 then
                      if n = 630 then J.r false 7 = 1 else False
                    else
                      if n < 632 then
                        if n = 631 then J.r false 7 = 2 else False
                      else
                        if n = 632 then J.r false 7 = 3 else False
                  else
                    if n < 634 then
                      if n = 633 then J.r false 7 = 8 else False
                    else
                      if n < 635 then
                        if n = 634 then ph J.toIndex false 7 0 else False
                      else
                        if n = 635 then ph J.toIndex false 7 1 else False
        else
          if n < 681 then
            if n < 658 then
              if n < 647 then
                if n < 641 then
                  if n < 638 then
                    if n < 637 then
                      if n = 636 then ph J.toIndex false 7 2 else False
                    else
                      if n = 637 then ph J.toIndex false 7 3 else False
                  else
                    if n < 639 then
                      if n = 638 then targeted J.toIndex false 7 0 0 else False
                    else
                      if n < 640 then
                        if n = 639 then targeted J.toIndex false 7 0 1 else False
                      else
                        if n = 640 then targeted J.toIndex false 7 0 2 else False
                else
                  if n < 644 then
                    if n < 642 then
                      if n = 641 then targeted J.toIndex false 7 0 3 else False
                    else
                      if n < 643 then
                        if n = 642 then targeted J.toIndex false 7 0 8 else False
                      else
                        if n = 643 then g J.toIndex true 0 5 else False
                  else
                    if n < 645 then
                      if n = 644 then targeted J.toIndex false 7 1 0 else False
                    else
                      if n < 646 then
                        if n = 645 then targeted J.toIndex false 7 1 1 else False
                      else
                        if n = 646 then targeted J.toIndex false 7 1 2 else False
              else
                if n < 652 then
                  if n < 649 then
                    if n < 648 then
                      if n = 647 then targeted J.toIndex false 7 1 3 else False
                    else
                      if n = 648 then targeted J.toIndex false 7 1 8 else False
                  else
                    if n < 650 then
                      if n = 649 then g J.toIndex true 1 5 else False
                    else
                      if n < 651 then
                        if n = 650 then targeted J.toIndex false 7 2 0 else False
                      else
                        if n = 651 then targeted J.toIndex false 7 2 1 else False
                else
                  if n < 655 then
                    if n < 653 then
                      if n = 652 then targeted J.toIndex false 7 2 2 else False
                    else
                      if n < 654 then
                        if n = 653 then targeted J.toIndex false 7 2 3 else False
                      else
                        if n = 654 then targeted J.toIndex false 7 2 8 else False
                  else
                    if n < 656 then
                      if n = 655 then g J.toIndex true 2 5 else False
                    else
                      if n < 657 then
                        if n = 656 then targeted J.toIndex false 7 3 0 else False
                      else
                        if n = 657 then targeted J.toIndex false 7 3 1 else False
            else
              if n < 669 then
                if n < 663 then
                  if n < 660 then
                    if n < 659 then
                      if n = 658 then targeted J.toIndex false 7 3 2 else False
                    else
                      if n = 659 then targeted J.toIndex false 7 3 3 else False
                  else
                    if n < 661 then
                      if n = 660 then targeted J.toIndex false 7 3 8 else False
                    else
                      if n < 662 then
                        if n = 661 then g J.toIndex true 3 5 else False
                      else
                        if n = 662 then targeted J.toIndex false 7 4 0 else False
                else
                  if n < 666 then
                    if n < 664 then
                      if n = 663 then targeted J.toIndex false 7 4 1 else False
                    else
                      if n < 665 then
                        if n = 664 then targeted J.toIndex false 7 4 2 else False
                      else
                        if n = 665 then targeted J.toIndex false 7 4 3 else False
                  else
                    if n < 667 then
                      if n = 666 then targeted J.toIndex false 7 4 8 else False
                    else
                      if n < 668 then
                        if n = 667 then g J.toIndex true 4 5 else False
                      else
                        if n = 668 then targeted J.toIndex false 7 5 0 else False
              else
                if n < 675 then
                  if n < 672 then
                    if n < 670 then
                      if n = 669 then targeted J.toIndex false 7 5 1 else False
                    else
                      if n < 671 then
                        if n = 670 then targeted J.toIndex false 7 5 2 else False
                      else
                        if n = 671 then targeted J.toIndex false 7 5 3 else False
                  else
                    if n < 673 then
                      if n = 672 then targeted J.toIndex false 7 5 8 else False
                    else
                      if n < 674 then
                        if n = 673 then g J.toIndex true 5 5 else False
                      else
                        if n = 674 then targeted J.toIndex false 7 6 0 else False
                else
                  if n < 678 then
                    if n < 676 then
                      if n = 675 then targeted J.toIndex false 7 6 1 else False
                    else
                      if n < 677 then
                        if n = 676 then targeted J.toIndex false 7 6 2 else False
                      else
                        if n = 677 then targeted J.toIndex false 7 6 3 else False
                  else
                    if n < 679 then
                      if n = 678 then targeted J.toIndex false 7 6 8 else False
                    else
                      if n < 680 then
                        if n = 679 then g J.toIndex true 6 5 else False
                      else
                        if n = 680 then own J.toIndex false 7 0 else False
          else
            if n < 704 then
              if n < 692 then
                if n < 686 then
                  if n < 683 then
                    if n < 682 then
                      if n = 681 then omitAt J.toIndex false 7 0 0 else False
                    else
                      if n = 682 then omitAt J.toIndex false 7 0 1 else False
                  else
                    if n < 684 then
                      if n = 683 then omitAt J.toIndex false 7 0 2 else False
                    else
                      if n < 685 then
                        if n = 684 then omitAt J.toIndex false 7 0 3 else False
                      else
                        if n = 685 then omitAt J.toIndex false 7 0 8 else False
                else
                  if n < 689 then
                    if n < 687 then
                      if n = 686 then own J.toIndex false 7 1 else False
                    else
                      if n < 688 then
                        if n = 687 then omitAt J.toIndex false 7 1 0 else False
                      else
                        if n = 688 then omitAt J.toIndex false 7 1 1 else False
                  else
                    if n < 690 then
                      if n = 689 then omitAt J.toIndex false 7 1 2 else False
                    else
                      if n < 691 then
                        if n = 690 then omitAt J.toIndex false 7 1 3 else False
                      else
                        if n = 691 then omitAt J.toIndex false 7 1 8 else False
              else
                if n < 698 then
                  if n < 695 then
                    if n < 693 then
                      if n = 692 then own J.toIndex false 7 2 else False
                    else
                      if n < 694 then
                        if n = 693 then omitAt J.toIndex false 7 2 0 else False
                      else
                        if n = 694 then omitAt J.toIndex false 7 2 1 else False
                  else
                    if n < 696 then
                      if n = 695 then omitAt J.toIndex false 7 2 2 else False
                    else
                      if n < 697 then
                        if n = 696 then omitAt J.toIndex false 7 2 3 else False
                      else
                        if n = 697 then omitAt J.toIndex false 7 2 8 else False
                else
                  if n < 701 then
                    if n < 699 then
                      if n = 698 then own J.toIndex false 7 3 else False
                    else
                      if n < 700 then
                        if n = 699 then omitAt J.toIndex false 7 3 0 else False
                      else
                        if n = 700 then omitAt J.toIndex false 7 3 1 else False
                  else
                    if n < 702 then
                      if n = 701 then omitAt J.toIndex false 7 3 2 else False
                    else
                      if n < 703 then
                        if n = 702 then omitAt J.toIndex false 7 3 3 else False
                      else
                        if n = 703 then omitAt J.toIndex false 7 3 8 else False
            else
              if n < 715 then
                if n < 709 then
                  if n < 706 then
                    if n < 705 then
                      if n = 704 then own J.toIndex false 7 4 else False
                    else
                      if n = 705 then omitAt J.toIndex false 7 4 0 else False
                  else
                    if n < 707 then
                      if n = 706 then omitAt J.toIndex false 7 4 1 else False
                    else
                      if n < 708 then
                        if n = 707 then omitAt J.toIndex false 7 4 2 else False
                      else
                        if n = 708 then omitAt J.toIndex false 7 4 3 else False
                else
                  if n < 712 then
                    if n < 710 then
                      if n = 709 then omitAt J.toIndex false 7 4 8 else False
                    else
                      if n < 711 then
                        if n = 710 then own J.toIndex false 7 5 else False
                      else
                        if n = 711 then omitAt J.toIndex false 7 5 0 else False
                  else
                    if n < 713 then
                      if n = 712 then omitAt J.toIndex false 7 5 1 else False
                    else
                      if n < 714 then
                        if n = 713 then omitAt J.toIndex false 7 5 2 else False
                      else
                        if n = 714 then omitAt J.toIndex false 7 5 3 else False
              else
                if n < 721 then
                  if n < 718 then
                    if n < 716 then
                      if n = 715 then omitAt J.toIndex false 7 5 8 else False
                    else
                      if n < 717 then
                        if n = 716 then own J.toIndex false 7 6 else False
                      else
                        if n = 717 then omitAt J.toIndex false 7 6 0 else False
                  else
                    if n < 719 then
                      if n = 718 then omitAt J.toIndex false 7 6 1 else False
                    else
                      if n < 720 then
                        if n = 719 then omitAt J.toIndex false 7 6 2 else False
                      else
                        if n = 720 then omitAt J.toIndex false 7 6 3 else False
                else
                  if n < 724 then
                    if n < 722 then
                      if n = 721 then omitAt J.toIndex false 7 6 8 else False
                    else
                      if n < 723 then
                        if n = 722 then own J.toIndex false 7 8 else False
                      else
                        if n = 723 then omitAt J.toIndex false 7 8 0 else False
                  else
                    if n < 725 then
                      if n = 724 then omitAt J.toIndex false 7 8 1 else False
                    else
                      if n < 726 then
                        if n = 725 then omitAt J.toIndex false 7 8 2 else False
                      else
                        if n = 726 then omitAt J.toIndex false 7 8 3 else False
  else
    if n < 1090 then
      if n < 908 then
        if n < 817 then
          if n < 772 then
            if n < 749 then
              if n < 738 then
                if n < 732 then
                  if n < 729 then
                    if n < 728 then
                      if n = 727 then omitAt J.toIndex false 7 8 8 else False
                    else
                      if n = 728 then own J.toIndex false 7 9 else False
                  else
                    if n < 730 then
                      if n = 729 then omitAt J.toIndex false 7 9 0 else False
                    else
                      if n < 731 then
                        if n = 730 then omitAt J.toIndex false 7 9 1 else False
                      else
                        if n = 731 then omitAt J.toIndex false 7 9 2 else False
                else
                  if n < 735 then
                    if n < 733 then
                      if n = 732 then omitAt J.toIndex false 7 9 3 else False
                    else
                      if n < 734 then
                        if n = 733 then omitAt J.toIndex false 7 9 8 else False
                      else
                        if n = 734 then J.r false 8 = 0 else False
                  else
                    if n < 736 then
                      if n = 735 then J.r false 8 = 1 else False
                    else
                      if n < 737 then
                        if n = 736 then J.r false 8 = 2 else False
                      else
                        if n = 737 then J.r false 8 = 3 else False
              else
                if n < 743 then
                  if n < 740 then
                    if n < 739 then
                      if n = 738 then J.r false 8 = 8 else False
                    else
                      if n = 739 then ph J.toIndex false 8 0 else False
                  else
                    if n < 741 then
                      if n = 740 then ph J.toIndex false 8 1 else False
                    else
                      if n < 742 then
                        if n = 741 then ph J.toIndex false 8 2 else False
                      else
                        if n = 742 then ph J.toIndex false 8 3 else False
                else
                  if n < 746 then
                    if n < 744 then
                      if n = 743 then targeted J.toIndex false 8 0 0 else False
                    else
                      if n < 745 then
                        if n = 744 then targeted J.toIndex false 8 0 1 else False
                      else
                        if n = 745 then targeted J.toIndex false 8 0 2 else False
                  else
                    if n < 747 then
                      if n = 746 then targeted J.toIndex false 8 0 3 else False
                    else
                      if n < 748 then
                        if n = 747 then targeted J.toIndex false 8 0 8 else False
                      else
                        if n = 748 then g J.toIndex true 0 6 else False
            else
              if n < 760 then
                if n < 754 then
                  if n < 751 then
                    if n < 750 then
                      if n = 749 then targeted J.toIndex false 8 1 0 else False
                    else
                      if n = 750 then targeted J.toIndex false 8 1 1 else False
                  else
                    if n < 752 then
                      if n = 751 then targeted J.toIndex false 8 1 2 else False
                    else
                      if n < 753 then
                        if n = 752 then targeted J.toIndex false 8 1 3 else False
                      else
                        if n = 753 then targeted J.toIndex false 8 1 8 else False
                else
                  if n < 757 then
                    if n < 755 then
                      if n = 754 then g J.toIndex true 1 6 else False
                    else
                      if n < 756 then
                        if n = 755 then targeted J.toIndex false 8 2 0 else False
                      else
                        if n = 756 then targeted J.toIndex false 8 2 1 else False
                  else
                    if n < 758 then
                      if n = 757 then targeted J.toIndex false 8 2 2 else False
                    else
                      if n < 759 then
                        if n = 758 then targeted J.toIndex false 8 2 3 else False
                      else
                        if n = 759 then targeted J.toIndex false 8 2 8 else False
              else
                if n < 766 then
                  if n < 763 then
                    if n < 761 then
                      if n = 760 then g J.toIndex true 2 6 else False
                    else
                      if n < 762 then
                        if n = 761 then targeted J.toIndex false 8 3 0 else False
                      else
                        if n = 762 then targeted J.toIndex false 8 3 1 else False
                  else
                    if n < 764 then
                      if n = 763 then targeted J.toIndex false 8 3 2 else False
                    else
                      if n < 765 then
                        if n = 764 then targeted J.toIndex false 8 3 3 else False
                      else
                        if n = 765 then targeted J.toIndex false 8 3 8 else False
                else
                  if n < 769 then
                    if n < 767 then
                      if n = 766 then g J.toIndex true 3 6 else False
                    else
                      if n < 768 then
                        if n = 767 then targeted J.toIndex false 8 4 0 else False
                      else
                        if n = 768 then targeted J.toIndex false 8 4 1 else False
                  else
                    if n < 770 then
                      if n = 769 then targeted J.toIndex false 8 4 2 else False
                    else
                      if n < 771 then
                        if n = 770 then targeted J.toIndex false 8 4 3 else False
                      else
                        if n = 771 then targeted J.toIndex false 8 4 8 else False
          else
            if n < 794 then
              if n < 783 then
                if n < 777 then
                  if n < 774 then
                    if n < 773 then
                      if n = 772 then g J.toIndex true 4 6 else False
                    else
                      if n = 773 then targeted J.toIndex false 8 5 0 else False
                  else
                    if n < 775 then
                      if n = 774 then targeted J.toIndex false 8 5 1 else False
                    else
                      if n < 776 then
                        if n = 775 then targeted J.toIndex false 8 5 2 else False
                      else
                        if n = 776 then targeted J.toIndex false 8 5 3 else False
                else
                  if n < 780 then
                    if n < 778 then
                      if n = 777 then targeted J.toIndex false 8 5 8 else False
                    else
                      if n < 779 then
                        if n = 778 then g J.toIndex true 5 6 else False
                      else
                        if n = 779 then targeted J.toIndex false 8 6 0 else False
                  else
                    if n < 781 then
                      if n = 780 then targeted J.toIndex false 8 6 1 else False
                    else
                      if n < 782 then
                        if n = 781 then targeted J.toIndex false 8 6 2 else False
                      else
                        if n = 782 then targeted J.toIndex false 8 6 3 else False
              else
                if n < 788 then
                  if n < 785 then
                    if n < 784 then
                      if n = 783 then targeted J.toIndex false 8 6 8 else False
                    else
                      if n = 784 then g J.toIndex true 6 6 else False
                  else
                    if n < 786 then
                      if n = 785 then own J.toIndex false 8 0 else False
                    else
                      if n < 787 then
                        if n = 786 then omitAt J.toIndex false 8 0 0 else False
                      else
                        if n = 787 then omitAt J.toIndex false 8 0 1 else False
                else
                  if n < 791 then
                    if n < 789 then
                      if n = 788 then omitAt J.toIndex false 8 0 2 else False
                    else
                      if n < 790 then
                        if n = 789 then omitAt J.toIndex false 8 0 3 else False
                      else
                        if n = 790 then omitAt J.toIndex false 8 0 8 else False
                  else
                    if n < 792 then
                      if n = 791 then own J.toIndex false 8 1 else False
                    else
                      if n < 793 then
                        if n = 792 then omitAt J.toIndex false 8 1 0 else False
                      else
                        if n = 793 then omitAt J.toIndex false 8 1 1 else False
            else
              if n < 805 then
                if n < 799 then
                  if n < 796 then
                    if n < 795 then
                      if n = 794 then omitAt J.toIndex false 8 1 2 else False
                    else
                      if n = 795 then omitAt J.toIndex false 8 1 3 else False
                  else
                    if n < 797 then
                      if n = 796 then omitAt J.toIndex false 8 1 8 else False
                    else
                      if n < 798 then
                        if n = 797 then own J.toIndex false 8 2 else False
                      else
                        if n = 798 then omitAt J.toIndex false 8 2 0 else False
                else
                  if n < 802 then
                    if n < 800 then
                      if n = 799 then omitAt J.toIndex false 8 2 1 else False
                    else
                      if n < 801 then
                        if n = 800 then omitAt J.toIndex false 8 2 2 else False
                      else
                        if n = 801 then omitAt J.toIndex false 8 2 3 else False
                  else
                    if n < 803 then
                      if n = 802 then omitAt J.toIndex false 8 2 8 else False
                    else
                      if n < 804 then
                        if n = 803 then own J.toIndex false 8 3 else False
                      else
                        if n = 804 then omitAt J.toIndex false 8 3 0 else False
              else
                if n < 811 then
                  if n < 808 then
                    if n < 806 then
                      if n = 805 then omitAt J.toIndex false 8 3 1 else False
                    else
                      if n < 807 then
                        if n = 806 then omitAt J.toIndex false 8 3 2 else False
                      else
                        if n = 807 then omitAt J.toIndex false 8 3 3 else False
                  else
                    if n < 809 then
                      if n = 808 then omitAt J.toIndex false 8 3 8 else False
                    else
                      if n < 810 then
                        if n = 809 then own J.toIndex false 8 4 else False
                      else
                        if n = 810 then omitAt J.toIndex false 8 4 0 else False
                else
                  if n < 814 then
                    if n < 812 then
                      if n = 811 then omitAt J.toIndex false 8 4 1 else False
                    else
                      if n < 813 then
                        if n = 812 then omitAt J.toIndex false 8 4 2 else False
                      else
                        if n = 813 then omitAt J.toIndex false 8 4 3 else False
                  else
                    if n < 815 then
                      if n = 814 then omitAt J.toIndex false 8 4 8 else False
                    else
                      if n < 816 then
                        if n = 815 then own J.toIndex false 8 5 else False
                      else
                        if n = 816 then omitAt J.toIndex false 8 5 0 else False
        else
          if n < 862 then
            if n < 839 then
              if n < 828 then
                if n < 822 then
                  if n < 819 then
                    if n < 818 then
                      if n = 817 then omitAt J.toIndex false 8 5 1 else False
                    else
                      if n = 818 then omitAt J.toIndex false 8 5 2 else False
                  else
                    if n < 820 then
                      if n = 819 then omitAt J.toIndex false 8 5 3 else False
                    else
                      if n < 821 then
                        if n = 820 then omitAt J.toIndex false 8 5 8 else False
                      else
                        if n = 821 then own J.toIndex false 8 6 else False
                else
                  if n < 825 then
                    if n < 823 then
                      if n = 822 then omitAt J.toIndex false 8 6 0 else False
                    else
                      if n < 824 then
                        if n = 823 then omitAt J.toIndex false 8 6 1 else False
                      else
                        if n = 824 then omitAt J.toIndex false 8 6 2 else False
                  else
                    if n < 826 then
                      if n = 825 then omitAt J.toIndex false 8 6 3 else False
                    else
                      if n < 827 then
                        if n = 826 then omitAt J.toIndex false 8 6 8 else False
                      else
                        if n = 827 then own J.toIndex false 8 7 else False
              else
                if n < 833 then
                  if n < 830 then
                    if n < 829 then
                      if n = 828 then omitAt J.toIndex false 8 7 0 else False
                    else
                      if n = 829 then omitAt J.toIndex false 8 7 1 else False
                  else
                    if n < 831 then
                      if n = 830 then omitAt J.toIndex false 8 7 2 else False
                    else
                      if n < 832 then
                        if n = 831 then omitAt J.toIndex false 8 7 3 else False
                      else
                        if n = 832 then omitAt J.toIndex false 8 7 8 else False
                else
                  if n < 836 then
                    if n < 834 then
                      if n = 833 then own J.toIndex false 8 9 else False
                    else
                      if n < 835 then
                        if n = 834 then omitAt J.toIndex false 8 9 0 else False
                      else
                        if n = 835 then omitAt J.toIndex false 8 9 1 else False
                  else
                    if n < 837 then
                      if n = 836 then omitAt J.toIndex false 8 9 2 else False
                    else
                      if n < 838 then
                        if n = 837 then omitAt J.toIndex false 8 9 3 else False
                      else
                        if n = 838 then omitAt J.toIndex false 8 9 8 else False
            else
              if n < 850 then
                if n < 844 then
                  if n < 841 then
                    if n < 840 then
                      if n = 839 then J.r false 9 = 0 else False
                    else
                      if n = 840 then J.r false 9 = 1 else False
                  else
                    if n < 842 then
                      if n = 841 then J.r false 9 = 2 else False
                    else
                      if n < 843 then
                        if n = 842 then J.r false 9 = 3 else False
                      else
                        if n = 843 then J.r false 9 = 8 else False
                else
                  if n < 847 then
                    if n < 845 then
                      if n = 844 then ph J.toIndex false 9 0 else False
                    else
                      if n < 846 then
                        if n = 845 then ph J.toIndex false 9 1 else False
                      else
                        if n = 846 then ph J.toIndex false 9 2 else False
                  else
                    if n < 848 then
                      if n = 847 then ph J.toIndex false 9 3 else False
                    else
                      if n < 849 then
                        if n = 848 then targeted J.toIndex false 9 0 0 else False
                      else
                        if n = 849 then targeted J.toIndex false 9 0 1 else False
              else
                if n < 856 then
                  if n < 853 then
                    if n < 851 then
                      if n = 850 then targeted J.toIndex false 9 0 2 else False
                    else
                      if n < 852 then
                        if n = 851 then targeted J.toIndex false 9 0 3 else False
                      else
                        if n = 852 then targeted J.toIndex false 9 0 8 else False
                  else
                    if n < 854 then
                      if n = 853 then g J.toIndex true 0 7 else False
                    else
                      if n < 855 then
                        if n = 854 then targeted J.toIndex false 9 1 0 else False
                      else
                        if n = 855 then targeted J.toIndex false 9 1 1 else False
                else
                  if n < 859 then
                    if n < 857 then
                      if n = 856 then targeted J.toIndex false 9 1 2 else False
                    else
                      if n < 858 then
                        if n = 857 then targeted J.toIndex false 9 1 3 else False
                      else
                        if n = 858 then targeted J.toIndex false 9 1 8 else False
                  else
                    if n < 860 then
                      if n = 859 then g J.toIndex true 1 7 else False
                    else
                      if n < 861 then
                        if n = 860 then targeted J.toIndex false 9 2 0 else False
                      else
                        if n = 861 then targeted J.toIndex false 9 2 1 else False
          else
            if n < 885 then
              if n < 873 then
                if n < 867 then
                  if n < 864 then
                    if n < 863 then
                      if n = 862 then targeted J.toIndex false 9 2 2 else False
                    else
                      if n = 863 then targeted J.toIndex false 9 2 3 else False
                  else
                    if n < 865 then
                      if n = 864 then targeted J.toIndex false 9 2 8 else False
                    else
                      if n < 866 then
                        if n = 865 then g J.toIndex true 2 7 else False
                      else
                        if n = 866 then targeted J.toIndex false 9 3 0 else False
                else
                  if n < 870 then
                    if n < 868 then
                      if n = 867 then targeted J.toIndex false 9 3 1 else False
                    else
                      if n < 869 then
                        if n = 868 then targeted J.toIndex false 9 3 2 else False
                      else
                        if n = 869 then targeted J.toIndex false 9 3 3 else False
                  else
                    if n < 871 then
                      if n = 870 then targeted J.toIndex false 9 3 8 else False
                    else
                      if n < 872 then
                        if n = 871 then g J.toIndex true 3 7 else False
                      else
                        if n = 872 then targeted J.toIndex false 9 4 0 else False
              else
                if n < 879 then
                  if n < 876 then
                    if n < 874 then
                      if n = 873 then targeted J.toIndex false 9 4 1 else False
                    else
                      if n < 875 then
                        if n = 874 then targeted J.toIndex false 9 4 2 else False
                      else
                        if n = 875 then targeted J.toIndex false 9 4 3 else False
                  else
                    if n < 877 then
                      if n = 876 then targeted J.toIndex false 9 4 8 else False
                    else
                      if n < 878 then
                        if n = 877 then g J.toIndex true 4 7 else False
                      else
                        if n = 878 then targeted J.toIndex false 9 5 0 else False
                else
                  if n < 882 then
                    if n < 880 then
                      if n = 879 then targeted J.toIndex false 9 5 1 else False
                    else
                      if n < 881 then
                        if n = 880 then targeted J.toIndex false 9 5 2 else False
                      else
                        if n = 881 then targeted J.toIndex false 9 5 3 else False
                  else
                    if n < 883 then
                      if n = 882 then targeted J.toIndex false 9 5 8 else False
                    else
                      if n < 884 then
                        if n = 883 then g J.toIndex true 5 7 else False
                      else
                        if n = 884 then targeted J.toIndex false 9 6 0 else False
            else
              if n < 896 then
                if n < 890 then
                  if n < 887 then
                    if n < 886 then
                      if n = 885 then targeted J.toIndex false 9 6 1 else False
                    else
                      if n = 886 then targeted J.toIndex false 9 6 2 else False
                  else
                    if n < 888 then
                      if n = 887 then targeted J.toIndex false 9 6 3 else False
                    else
                      if n < 889 then
                        if n = 888 then targeted J.toIndex false 9 6 8 else False
                      else
                        if n = 889 then g J.toIndex true 6 7 else False
                else
                  if n < 893 then
                    if n < 891 then
                      if n = 890 then own J.toIndex false 9 0 else False
                    else
                      if n < 892 then
                        if n = 891 then omitAt J.toIndex false 9 0 0 else False
                      else
                        if n = 892 then omitAt J.toIndex false 9 0 1 else False
                  else
                    if n < 894 then
                      if n = 893 then omitAt J.toIndex false 9 0 2 else False
                    else
                      if n < 895 then
                        if n = 894 then omitAt J.toIndex false 9 0 3 else False
                      else
                        if n = 895 then omitAt J.toIndex false 9 0 8 else False
              else
                if n < 902 then
                  if n < 899 then
                    if n < 897 then
                      if n = 896 then own J.toIndex false 9 1 else False
                    else
                      if n < 898 then
                        if n = 897 then omitAt J.toIndex false 9 1 0 else False
                      else
                        if n = 898 then omitAt J.toIndex false 9 1 1 else False
                  else
                    if n < 900 then
                      if n = 899 then omitAt J.toIndex false 9 1 2 else False
                    else
                      if n < 901 then
                        if n = 900 then omitAt J.toIndex false 9 1 3 else False
                      else
                        if n = 901 then omitAt J.toIndex false 9 1 8 else False
                else
                  if n < 905 then
                    if n < 903 then
                      if n = 902 then own J.toIndex false 9 2 else False
                    else
                      if n < 904 then
                        if n = 903 then omitAt J.toIndex false 9 2 0 else False
                      else
                        if n = 904 then omitAt J.toIndex false 9 2 1 else False
                  else
                    if n < 906 then
                      if n = 905 then omitAt J.toIndex false 9 2 2 else False
                    else
                      if n < 907 then
                        if n = 906 then omitAt J.toIndex false 9 2 3 else False
                      else
                        if n = 907 then omitAt J.toIndex false 9 2 8 else False
      else
        if n < 999 then
          if n < 953 then
            if n < 930 then
              if n < 919 then
                if n < 913 then
                  if n < 910 then
                    if n < 909 then
                      if n = 908 then own J.toIndex false 9 3 else False
                    else
                      if n = 909 then omitAt J.toIndex false 9 3 0 else False
                  else
                    if n < 911 then
                      if n = 910 then omitAt J.toIndex false 9 3 1 else False
                    else
                      if n < 912 then
                        if n = 911 then omitAt J.toIndex false 9 3 2 else False
                      else
                        if n = 912 then omitAt J.toIndex false 9 3 3 else False
                else
                  if n < 916 then
                    if n < 914 then
                      if n = 913 then omitAt J.toIndex false 9 3 8 else False
                    else
                      if n < 915 then
                        if n = 914 then own J.toIndex false 9 4 else False
                      else
                        if n = 915 then omitAt J.toIndex false 9 4 0 else False
                  else
                    if n < 917 then
                      if n = 916 then omitAt J.toIndex false 9 4 1 else False
                    else
                      if n < 918 then
                        if n = 917 then omitAt J.toIndex false 9 4 2 else False
                      else
                        if n = 918 then omitAt J.toIndex false 9 4 3 else False
              else
                if n < 924 then
                  if n < 921 then
                    if n < 920 then
                      if n = 919 then omitAt J.toIndex false 9 4 8 else False
                    else
                      if n = 920 then own J.toIndex false 9 5 else False
                  else
                    if n < 922 then
                      if n = 921 then omitAt J.toIndex false 9 5 0 else False
                    else
                      if n < 923 then
                        if n = 922 then omitAt J.toIndex false 9 5 1 else False
                      else
                        if n = 923 then omitAt J.toIndex false 9 5 2 else False
                else
                  if n < 927 then
                    if n < 925 then
                      if n = 924 then omitAt J.toIndex false 9 5 3 else False
                    else
                      if n < 926 then
                        if n = 925 then omitAt J.toIndex false 9 5 8 else False
                      else
                        if n = 926 then own J.toIndex false 9 6 else False
                  else
                    if n < 928 then
                      if n = 927 then omitAt J.toIndex false 9 6 0 else False
                    else
                      if n < 929 then
                        if n = 928 then omitAt J.toIndex false 9 6 1 else False
                      else
                        if n = 929 then omitAt J.toIndex false 9 6 2 else False
            else
              if n < 941 then
                if n < 935 then
                  if n < 932 then
                    if n < 931 then
                      if n = 930 then omitAt J.toIndex false 9 6 3 else False
                    else
                      if n = 931 then omitAt J.toIndex false 9 6 8 else False
                  else
                    if n < 933 then
                      if n = 932 then own J.toIndex false 9 7 else False
                    else
                      if n < 934 then
                        if n = 933 then omitAt J.toIndex false 9 7 0 else False
                      else
                        if n = 934 then omitAt J.toIndex false 9 7 1 else False
                else
                  if n < 938 then
                    if n < 936 then
                      if n = 935 then omitAt J.toIndex false 9 7 2 else False
                    else
                      if n < 937 then
                        if n = 936 then omitAt J.toIndex false 9 7 3 else False
                      else
                        if n = 937 then omitAt J.toIndex false 9 7 8 else False
                  else
                    if n < 939 then
                      if n = 938 then own J.toIndex false 9 8 else False
                    else
                      if n < 940 then
                        if n = 939 then omitAt J.toIndex false 9 8 0 else False
                      else
                        if n = 940 then omitAt J.toIndex false 9 8 1 else False
              else
                if n < 947 then
                  if n < 944 then
                    if n < 942 then
                      if n = 941 then omitAt J.toIndex false 9 8 2 else False
                    else
                      if n < 943 then
                        if n = 942 then omitAt J.toIndex false 9 8 3 else False
                      else
                        if n = 943 then omitAt J.toIndex false 9 8 8 else False
                  else
                    if n < 945 then
                      if n = 944 then J.r true 0 = 0 else False
                    else
                      if n < 946 then
                        if n = 945 then J.r true 0 = 1 else False
                      else
                        if n = 946 then J.r true 0 = 2 else False
                else
                  if n < 950 then
                    if n < 948 then
                      if n = 947 then J.r true 0 = 3 else False
                    else
                      if n < 949 then
                        if n = 948 then J.r true 0 = 4 else False
                      else
                        if n = 949 then J.r true 0 = 5 else False
                  else
                    if n < 951 then
                      if n = 950 then J.r true 0 = 6 else False
                    else
                      if n < 952 then
                        if n = 951 then J.r true 0 = 7 else False
                      else
                        if n = 952 then ph J.toIndex true 0 0 else False
          else
            if n < 976 then
              if n < 964 then
                if n < 958 then
                  if n < 955 then
                    if n < 954 then
                      if n = 953 then ph J.toIndex true 0 1 else False
                    else
                      if n = 954 then ph J.toIndex true 0 2 else False
                  else
                    if n < 956 then
                      if n = 955 then ph J.toIndex true 0 3 else False
                    else
                      if n < 957 then
                        if n = 956 then pure J.toIndex true 0 else False
                      else
                        if n = 957 then pure J.toIndex true 1 else False
                else
                  if n < 961 then
                    if n < 959 then
                      if n = 958 then pure J.toIndex true 2 else False
                    else
                      if n < 960 then
                        if n = 959 then pure J.toIndex true 3 else False
                      else
                        if n = 960 then omitAt J.toIndex true 0 1 0 else False
                  else
                    if n < 962 then
                      if n = 961 then omitAt J.toIndex true 0 1 1 else False
                    else
                      if n < 963 then
                        if n = 962 then omitAt J.toIndex true 0 1 2 else False
                      else
                        if n = 963 then omitAt J.toIndex true 0 1 3 else False
              else
                if n < 970 then
                  if n < 967 then
                    if n < 965 then
                      if n = 964 then omitAt J.toIndex true 0 1 4 else False
                    else
                      if n < 966 then
                        if n = 965 then omitAt J.toIndex true 0 1 5 else False
                      else
                        if n = 966 then omitAt J.toIndex true 0 1 6 else False
                  else
                    if n < 968 then
                      if n = 967 then omitAt J.toIndex true 0 1 7 else False
                    else
                      if n < 969 then
                        if n = 968 then omitAt J.toIndex true 0 2 0 else False
                      else
                        if n = 969 then omitAt J.toIndex true 0 2 1 else False
                else
                  if n < 973 then
                    if n < 971 then
                      if n = 970 then omitAt J.toIndex true 0 2 2 else False
                    else
                      if n < 972 then
                        if n = 971 then omitAt J.toIndex true 0 2 3 else False
                      else
                        if n = 972 then omitAt J.toIndex true 0 2 4 else False
                  else
                    if n < 974 then
                      if n = 973 then omitAt J.toIndex true 0 2 5 else False
                    else
                      if n < 975 then
                        if n = 974 then omitAt J.toIndex true 0 2 6 else False
                      else
                        if n = 975 then omitAt J.toIndex true 0 2 7 else False
            else
              if n < 987 then
                if n < 981 then
                  if n < 978 then
                    if n < 977 then
                      if n = 976 then omitAt J.toIndex true 0 3 0 else False
                    else
                      if n = 977 then omitAt J.toIndex true 0 3 1 else False
                  else
                    if n < 979 then
                      if n = 978 then omitAt J.toIndex true 0 3 2 else False
                    else
                      if n < 980 then
                        if n = 979 then omitAt J.toIndex true 0 3 3 else False
                      else
                        if n = 980 then omitAt J.toIndex true 0 3 4 else False
                else
                  if n < 984 then
                    if n < 982 then
                      if n = 981 then omitAt J.toIndex true 0 3 5 else False
                    else
                      if n < 983 then
                        if n = 982 then omitAt J.toIndex true 0 3 6 else False
                      else
                        if n = 983 then omitAt J.toIndex true 0 3 7 else False
                  else
                    if n < 985 then
                      if n = 984 then omitAt J.toIndex true 0 4 0 else False
                    else
                      if n < 986 then
                        if n = 985 then omitAt J.toIndex true 0 4 1 else False
                      else
                        if n = 986 then omitAt J.toIndex true 0 4 2 else False
              else
                if n < 993 then
                  if n < 990 then
                    if n < 988 then
                      if n = 987 then omitAt J.toIndex true 0 4 3 else False
                    else
                      if n < 989 then
                        if n = 988 then omitAt J.toIndex true 0 4 4 else False
                      else
                        if n = 989 then omitAt J.toIndex true 0 4 5 else False
                  else
                    if n < 991 then
                      if n = 990 then omitAt J.toIndex true 0 4 6 else False
                    else
                      if n < 992 then
                        if n = 991 then omitAt J.toIndex true 0 4 7 else False
                      else
                        if n = 992 then omitAt J.toIndex true 0 5 0 else False
                else
                  if n < 996 then
                    if n < 994 then
                      if n = 993 then omitAt J.toIndex true 0 5 1 else False
                    else
                      if n < 995 then
                        if n = 994 then omitAt J.toIndex true 0 5 2 else False
                      else
                        if n = 995 then omitAt J.toIndex true 0 5 3 else False
                  else
                    if n < 997 then
                      if n = 996 then omitAt J.toIndex true 0 5 4 else False
                    else
                      if n < 998 then
                        if n = 997 then omitAt J.toIndex true 0 5 5 else False
                      else
                        if n = 998 then omitAt J.toIndex true 0 5 6 else False
        else
          if n < 1044 then
            if n < 1021 then
              if n < 1010 then
                if n < 1004 then
                  if n < 1001 then
                    if n < 1000 then
                      if n = 999 then omitAt J.toIndex true 0 5 7 else False
                    else
                      if n = 1000 then omitAt J.toIndex true 0 6 0 else False
                  else
                    if n < 1002 then
                      if n = 1001 then omitAt J.toIndex true 0 6 1 else False
                    else
                      if n < 1003 then
                        if n = 1002 then omitAt J.toIndex true 0 6 2 else False
                      else
                        if n = 1003 then omitAt J.toIndex true 0 6 3 else False
                else
                  if n < 1007 then
                    if n < 1005 then
                      if n = 1004 then omitAt J.toIndex true 0 6 4 else False
                    else
                      if n < 1006 then
                        if n = 1005 then omitAt J.toIndex true 0 6 5 else False
                      else
                        if n = 1006 then omitAt J.toIndex true 0 6 6 else False
                  else
                    if n < 1008 then
                      if n = 1007 then omitAt J.toIndex true 0 6 7 else False
                    else
                      if n < 1009 then
                        if n = 1008 then J.r true 1 = 0 else False
                      else
                        if n = 1009 then J.r true 1 = 1 else False
              else
                if n < 1015 then
                  if n < 1012 then
                    if n < 1011 then
                      if n = 1010 then J.r true 1 = 2 else False
                    else
                      if n = 1011 then J.r true 1 = 3 else False
                  else
                    if n < 1013 then
                      if n = 1012 then J.r true 1 = 4 else False
                    else
                      if n < 1014 then
                        if n = 1013 then J.r true 1 = 5 else False
                      else
                        if n = 1014 then J.r true 1 = 6 else False
                else
                  if n < 1018 then
                    if n < 1016 then
                      if n = 1015 then J.r true 1 = 7 else False
                    else
                      if n < 1017 then
                        if n = 1016 then ph J.toIndex true 1 0 else False
                      else
                        if n = 1017 then ph J.toIndex true 1 1 else False
                  else
                    if n < 1019 then
                      if n = 1018 then ph J.toIndex true 1 2 else False
                    else
                      if n < 1020 then
                        if n = 1019 then ph J.toIndex true 1 3 else False
                      else
                        if n = 1020 then omitAt J.toIndex true 1 0 0 else False
            else
              if n < 1032 then
                if n < 1026 then
                  if n < 1023 then
                    if n < 1022 then
                      if n = 1021 then omitAt J.toIndex true 1 0 1 else False
                    else
                      if n = 1022 then omitAt J.toIndex true 1 0 2 else False
                  else
                    if n < 1024 then
                      if n = 1023 then omitAt J.toIndex true 1 0 3 else False
                    else
                      if n < 1025 then
                        if n = 1024 then omitAt J.toIndex true 1 0 4 else False
                      else
                        if n = 1025 then omitAt J.toIndex true 1 0 5 else False
                else
                  if n < 1029 then
                    if n < 1027 then
                      if n = 1026 then omitAt J.toIndex true 1 0 6 else False
                    else
                      if n < 1028 then
                        if n = 1027 then omitAt J.toIndex true 1 0 7 else False
                      else
                        if n = 1028 then omitAt J.toIndex true 1 2 0 else False
                  else
                    if n < 1030 then
                      if n = 1029 then omitAt J.toIndex true 1 2 1 else False
                    else
                      if n < 1031 then
                        if n = 1030 then omitAt J.toIndex true 1 2 2 else False
                      else
                        if n = 1031 then omitAt J.toIndex true 1 2 3 else False
              else
                if n < 1038 then
                  if n < 1035 then
                    if n < 1033 then
                      if n = 1032 then omitAt J.toIndex true 1 2 4 else False
                    else
                      if n < 1034 then
                        if n = 1033 then omitAt J.toIndex true 1 2 5 else False
                      else
                        if n = 1034 then omitAt J.toIndex true 1 2 6 else False
                  else
                    if n < 1036 then
                      if n = 1035 then omitAt J.toIndex true 1 2 7 else False
                    else
                      if n < 1037 then
                        if n = 1036 then omitAt J.toIndex true 1 3 0 else False
                      else
                        if n = 1037 then omitAt J.toIndex true 1 3 1 else False
                else
                  if n < 1041 then
                    if n < 1039 then
                      if n = 1038 then omitAt J.toIndex true 1 3 2 else False
                    else
                      if n < 1040 then
                        if n = 1039 then omitAt J.toIndex true 1 3 3 else False
                      else
                        if n = 1040 then omitAt J.toIndex true 1 3 4 else False
                  else
                    if n < 1042 then
                      if n = 1041 then omitAt J.toIndex true 1 3 5 else False
                    else
                      if n < 1043 then
                        if n = 1042 then omitAt J.toIndex true 1 3 6 else False
                      else
                        if n = 1043 then omitAt J.toIndex true 1 3 7 else False
          else
            if n < 1067 then
              if n < 1055 then
                if n < 1049 then
                  if n < 1046 then
                    if n < 1045 then
                      if n = 1044 then omitAt J.toIndex true 1 4 0 else False
                    else
                      if n = 1045 then omitAt J.toIndex true 1 4 1 else False
                  else
                    if n < 1047 then
                      if n = 1046 then omitAt J.toIndex true 1 4 2 else False
                    else
                      if n < 1048 then
                        if n = 1047 then omitAt J.toIndex true 1 4 3 else False
                      else
                        if n = 1048 then omitAt J.toIndex true 1 4 4 else False
                else
                  if n < 1052 then
                    if n < 1050 then
                      if n = 1049 then omitAt J.toIndex true 1 4 5 else False
                    else
                      if n < 1051 then
                        if n = 1050 then omitAt J.toIndex true 1 4 6 else False
                      else
                        if n = 1051 then omitAt J.toIndex true 1 4 7 else False
                  else
                    if n < 1053 then
                      if n = 1052 then omitAt J.toIndex true 1 5 0 else False
                    else
                      if n < 1054 then
                        if n = 1053 then omitAt J.toIndex true 1 5 1 else False
                      else
                        if n = 1054 then omitAt J.toIndex true 1 5 2 else False
              else
                if n < 1061 then
                  if n < 1058 then
                    if n < 1056 then
                      if n = 1055 then omitAt J.toIndex true 1 5 3 else False
                    else
                      if n < 1057 then
                        if n = 1056 then omitAt J.toIndex true 1 5 4 else False
                      else
                        if n = 1057 then omitAt J.toIndex true 1 5 5 else False
                  else
                    if n < 1059 then
                      if n = 1058 then omitAt J.toIndex true 1 5 6 else False
                    else
                      if n < 1060 then
                        if n = 1059 then omitAt J.toIndex true 1 5 7 else False
                      else
                        if n = 1060 then omitAt J.toIndex true 1 6 0 else False
                else
                  if n < 1064 then
                    if n < 1062 then
                      if n = 1061 then omitAt J.toIndex true 1 6 1 else False
                    else
                      if n < 1063 then
                        if n = 1062 then omitAt J.toIndex true 1 6 2 else False
                      else
                        if n = 1063 then omitAt J.toIndex true 1 6 3 else False
                  else
                    if n < 1065 then
                      if n = 1064 then omitAt J.toIndex true 1 6 4 else False
                    else
                      if n < 1066 then
                        if n = 1065 then omitAt J.toIndex true 1 6 5 else False
                      else
                        if n = 1066 then omitAt J.toIndex true 1 6 6 else False
            else
              if n < 1078 then
                if n < 1072 then
                  if n < 1069 then
                    if n < 1068 then
                      if n = 1067 then omitAt J.toIndex true 1 6 7 else False
                    else
                      if n = 1068 then J.r true 2 = 0 else False
                  else
                    if n < 1070 then
                      if n = 1069 then J.r true 2 = 1 else False
                    else
                      if n < 1071 then
                        if n = 1070 then J.r true 2 = 2 else False
                      else
                        if n = 1071 then J.r true 2 = 3 else False
                else
                  if n < 1075 then
                    if n < 1073 then
                      if n = 1072 then J.r true 2 = 4 else False
                    else
                      if n < 1074 then
                        if n = 1073 then J.r true 2 = 5 else False
                      else
                        if n = 1074 then J.r true 2 = 6 else False
                  else
                    if n < 1076 then
                      if n = 1075 then J.r true 2 = 7 else False
                    else
                      if n < 1077 then
                        if n = 1076 then ph J.toIndex true 2 0 else False
                      else
                        if n = 1077 then ph J.toIndex true 2 1 else False
              else
                if n < 1084 then
                  if n < 1081 then
                    if n < 1079 then
                      if n = 1078 then ph J.toIndex true 2 2 else False
                    else
                      if n < 1080 then
                        if n = 1079 then ph J.toIndex true 2 3 else False
                      else
                        if n = 1080 then omitAt J.toIndex true 2 0 0 else False
                  else
                    if n < 1082 then
                      if n = 1081 then omitAt J.toIndex true 2 0 1 else False
                    else
                      if n < 1083 then
                        if n = 1082 then omitAt J.toIndex true 2 0 2 else False
                      else
                        if n = 1083 then omitAt J.toIndex true 2 0 3 else False
                else
                  if n < 1087 then
                    if n < 1085 then
                      if n = 1084 then omitAt J.toIndex true 2 0 4 else False
                    else
                      if n < 1086 then
                        if n = 1085 then omitAt J.toIndex true 2 0 5 else False
                      else
                        if n = 1086 then omitAt J.toIndex true 2 0 6 else False
                  else
                    if n < 1088 then
                      if n = 1087 then omitAt J.toIndex true 2 0 7 else False
                    else
                      if n < 1089 then
                        if n = 1088 then omitAt J.toIndex true 2 1 0 else False
                      else
                        if n = 1089 then omitAt J.toIndex true 2 1 1 else False
    else
      if n < 1272 then
        if n < 1181 then
          if n < 1135 then
            if n < 1112 then
              if n < 1101 then
                if n < 1095 then
                  if n < 1092 then
                    if n < 1091 then
                      if n = 1090 then omitAt J.toIndex true 2 1 2 else False
                    else
                      if n = 1091 then omitAt J.toIndex true 2 1 3 else False
                  else
                    if n < 1093 then
                      if n = 1092 then omitAt J.toIndex true 2 1 4 else False
                    else
                      if n < 1094 then
                        if n = 1093 then omitAt J.toIndex true 2 1 5 else False
                      else
                        if n = 1094 then omitAt J.toIndex true 2 1 6 else False
                else
                  if n < 1098 then
                    if n < 1096 then
                      if n = 1095 then omitAt J.toIndex true 2 1 7 else False
                    else
                      if n < 1097 then
                        if n = 1096 then omitAt J.toIndex true 2 3 0 else False
                      else
                        if n = 1097 then omitAt J.toIndex true 2 3 1 else False
                  else
                    if n < 1099 then
                      if n = 1098 then omitAt J.toIndex true 2 3 2 else False
                    else
                      if n < 1100 then
                        if n = 1099 then omitAt J.toIndex true 2 3 3 else False
                      else
                        if n = 1100 then omitAt J.toIndex true 2 3 4 else False
              else
                if n < 1106 then
                  if n < 1103 then
                    if n < 1102 then
                      if n = 1101 then omitAt J.toIndex true 2 3 5 else False
                    else
                      if n = 1102 then omitAt J.toIndex true 2 3 6 else False
                  else
                    if n < 1104 then
                      if n = 1103 then omitAt J.toIndex true 2 3 7 else False
                    else
                      if n < 1105 then
                        if n = 1104 then omitAt J.toIndex true 2 4 0 else False
                      else
                        if n = 1105 then omitAt J.toIndex true 2 4 1 else False
                else
                  if n < 1109 then
                    if n < 1107 then
                      if n = 1106 then omitAt J.toIndex true 2 4 2 else False
                    else
                      if n < 1108 then
                        if n = 1107 then omitAt J.toIndex true 2 4 3 else False
                      else
                        if n = 1108 then omitAt J.toIndex true 2 4 4 else False
                  else
                    if n < 1110 then
                      if n = 1109 then omitAt J.toIndex true 2 4 5 else False
                    else
                      if n < 1111 then
                        if n = 1110 then omitAt J.toIndex true 2 4 6 else False
                      else
                        if n = 1111 then omitAt J.toIndex true 2 4 7 else False
            else
              if n < 1123 then
                if n < 1117 then
                  if n < 1114 then
                    if n < 1113 then
                      if n = 1112 then omitAt J.toIndex true 2 5 0 else False
                    else
                      if n = 1113 then omitAt J.toIndex true 2 5 1 else False
                  else
                    if n < 1115 then
                      if n = 1114 then omitAt J.toIndex true 2 5 2 else False
                    else
                      if n < 1116 then
                        if n = 1115 then omitAt J.toIndex true 2 5 3 else False
                      else
                        if n = 1116 then omitAt J.toIndex true 2 5 4 else False
                else
                  if n < 1120 then
                    if n < 1118 then
                      if n = 1117 then omitAt J.toIndex true 2 5 5 else False
                    else
                      if n < 1119 then
                        if n = 1118 then omitAt J.toIndex true 2 5 6 else False
                      else
                        if n = 1119 then omitAt J.toIndex true 2 5 7 else False
                  else
                    if n < 1121 then
                      if n = 1120 then omitAt J.toIndex true 2 6 0 else False
                    else
                      if n < 1122 then
                        if n = 1121 then omitAt J.toIndex true 2 6 1 else False
                      else
                        if n = 1122 then omitAt J.toIndex true 2 6 2 else False
              else
                if n < 1129 then
                  if n < 1126 then
                    if n < 1124 then
                      if n = 1123 then omitAt J.toIndex true 2 6 3 else False
                    else
                      if n < 1125 then
                        if n = 1124 then omitAt J.toIndex true 2 6 4 else False
                      else
                        if n = 1125 then omitAt J.toIndex true 2 6 5 else False
                  else
                    if n < 1127 then
                      if n = 1126 then omitAt J.toIndex true 2 6 6 else False
                    else
                      if n < 1128 then
                        if n = 1127 then omitAt J.toIndex true 2 6 7 else False
                      else
                        if n = 1128 then J.r true 3 = 0 else False
                else
                  if n < 1132 then
                    if n < 1130 then
                      if n = 1129 then J.r true 3 = 1 else False
                    else
                      if n < 1131 then
                        if n = 1130 then J.r true 3 = 2 else False
                      else
                        if n = 1131 then J.r true 3 = 3 else False
                  else
                    if n < 1133 then
                      if n = 1132 then J.r true 3 = 4 else False
                    else
                      if n < 1134 then
                        if n = 1133 then J.r true 3 = 5 else False
                      else
                        if n = 1134 then J.r true 3 = 6 else False
          else
            if n < 1158 then
              if n < 1146 then
                if n < 1140 then
                  if n < 1137 then
                    if n < 1136 then
                      if n = 1135 then J.r true 3 = 7 else False
                    else
                      if n = 1136 then ph J.toIndex true 3 0 else False
                  else
                    if n < 1138 then
                      if n = 1137 then ph J.toIndex true 3 1 else False
                    else
                      if n < 1139 then
                        if n = 1138 then ph J.toIndex true 3 2 else False
                      else
                        if n = 1139 then ph J.toIndex true 3 3 else False
                else
                  if n < 1143 then
                    if n < 1141 then
                      if n = 1140 then omitAt J.toIndex true 3 0 0 else False
                    else
                      if n < 1142 then
                        if n = 1141 then omitAt J.toIndex true 3 0 1 else False
                      else
                        if n = 1142 then omitAt J.toIndex true 3 0 2 else False
                  else
                    if n < 1144 then
                      if n = 1143 then omitAt J.toIndex true 3 0 3 else False
                    else
                      if n < 1145 then
                        if n = 1144 then omitAt J.toIndex true 3 0 4 else False
                      else
                        if n = 1145 then omitAt J.toIndex true 3 0 5 else False
              else
                if n < 1152 then
                  if n < 1149 then
                    if n < 1147 then
                      if n = 1146 then omitAt J.toIndex true 3 0 6 else False
                    else
                      if n < 1148 then
                        if n = 1147 then omitAt J.toIndex true 3 0 7 else False
                      else
                        if n = 1148 then omitAt J.toIndex true 3 1 0 else False
                  else
                    if n < 1150 then
                      if n = 1149 then omitAt J.toIndex true 3 1 1 else False
                    else
                      if n < 1151 then
                        if n = 1150 then omitAt J.toIndex true 3 1 2 else False
                      else
                        if n = 1151 then omitAt J.toIndex true 3 1 3 else False
                else
                  if n < 1155 then
                    if n < 1153 then
                      if n = 1152 then omitAt J.toIndex true 3 1 4 else False
                    else
                      if n < 1154 then
                        if n = 1153 then omitAt J.toIndex true 3 1 5 else False
                      else
                        if n = 1154 then omitAt J.toIndex true 3 1 6 else False
                  else
                    if n < 1156 then
                      if n = 1155 then omitAt J.toIndex true 3 1 7 else False
                    else
                      if n < 1157 then
                        if n = 1156 then omitAt J.toIndex true 3 2 0 else False
                      else
                        if n = 1157 then omitAt J.toIndex true 3 2 1 else False
            else
              if n < 1169 then
                if n < 1163 then
                  if n < 1160 then
                    if n < 1159 then
                      if n = 1158 then omitAt J.toIndex true 3 2 2 else False
                    else
                      if n = 1159 then omitAt J.toIndex true 3 2 3 else False
                  else
                    if n < 1161 then
                      if n = 1160 then omitAt J.toIndex true 3 2 4 else False
                    else
                      if n < 1162 then
                        if n = 1161 then omitAt J.toIndex true 3 2 5 else False
                      else
                        if n = 1162 then omitAt J.toIndex true 3 2 6 else False
                else
                  if n < 1166 then
                    if n < 1164 then
                      if n = 1163 then omitAt J.toIndex true 3 2 7 else False
                    else
                      if n < 1165 then
                        if n = 1164 then omitAt J.toIndex true 3 4 0 else False
                      else
                        if n = 1165 then omitAt J.toIndex true 3 4 1 else False
                  else
                    if n < 1167 then
                      if n = 1166 then omitAt J.toIndex true 3 4 2 else False
                    else
                      if n < 1168 then
                        if n = 1167 then omitAt J.toIndex true 3 4 3 else False
                      else
                        if n = 1168 then omitAt J.toIndex true 3 4 4 else False
              else
                if n < 1175 then
                  if n < 1172 then
                    if n < 1170 then
                      if n = 1169 then omitAt J.toIndex true 3 4 5 else False
                    else
                      if n < 1171 then
                        if n = 1170 then omitAt J.toIndex true 3 4 6 else False
                      else
                        if n = 1171 then omitAt J.toIndex true 3 4 7 else False
                  else
                    if n < 1173 then
                      if n = 1172 then omitAt J.toIndex true 3 5 0 else False
                    else
                      if n < 1174 then
                        if n = 1173 then omitAt J.toIndex true 3 5 1 else False
                      else
                        if n = 1174 then omitAt J.toIndex true 3 5 2 else False
                else
                  if n < 1178 then
                    if n < 1176 then
                      if n = 1175 then omitAt J.toIndex true 3 5 3 else False
                    else
                      if n < 1177 then
                        if n = 1176 then omitAt J.toIndex true 3 5 4 else False
                      else
                        if n = 1177 then omitAt J.toIndex true 3 5 5 else False
                  else
                    if n < 1179 then
                      if n = 1178 then omitAt J.toIndex true 3 5 6 else False
                    else
                      if n < 1180 then
                        if n = 1179 then omitAt J.toIndex true 3 5 7 else False
                      else
                        if n = 1180 then omitAt J.toIndex true 3 6 0 else False
        else
          if n < 1226 then
            if n < 1203 then
              if n < 1192 then
                if n < 1186 then
                  if n < 1183 then
                    if n < 1182 then
                      if n = 1181 then omitAt J.toIndex true 3 6 1 else False
                    else
                      if n = 1182 then omitAt J.toIndex true 3 6 2 else False
                  else
                    if n < 1184 then
                      if n = 1183 then omitAt J.toIndex true 3 6 3 else False
                    else
                      if n < 1185 then
                        if n = 1184 then omitAt J.toIndex true 3 6 4 else False
                      else
                        if n = 1185 then omitAt J.toIndex true 3 6 5 else False
                else
                  if n < 1189 then
                    if n < 1187 then
                      if n = 1186 then omitAt J.toIndex true 3 6 6 else False
                    else
                      if n < 1188 then
                        if n = 1187 then omitAt J.toIndex true 3 6 7 else False
                      else
                        if n = 1188 then J.r true 4 = 0 else False
                  else
                    if n < 1190 then
                      if n = 1189 then J.r true 4 = 1 else False
                    else
                      if n < 1191 then
                        if n = 1190 then J.r true 4 = 2 else False
                      else
                        if n = 1191 then J.r true 4 = 3 else False
              else
                if n < 1197 then
                  if n < 1194 then
                    if n < 1193 then
                      if n = 1192 then J.r true 4 = 4 else False
                    else
                      if n = 1193 then J.r true 4 = 5 else False
                  else
                    if n < 1195 then
                      if n = 1194 then J.r true 4 = 6 else False
                    else
                      if n < 1196 then
                        if n = 1195 then J.r true 4 = 7 else False
                      else
                        if n = 1196 then ph J.toIndex true 4 0 else False
                else
                  if n < 1200 then
                    if n < 1198 then
                      if n = 1197 then ph J.toIndex true 4 1 else False
                    else
                      if n < 1199 then
                        if n = 1198 then ph J.toIndex true 4 2 else False
                      else
                        if n = 1199 then ph J.toIndex true 4 3 else False
                  else
                    if n < 1201 then
                      if n = 1200 then omitAt J.toIndex true 4 0 0 else False
                    else
                      if n < 1202 then
                        if n = 1201 then omitAt J.toIndex true 4 0 1 else False
                      else
                        if n = 1202 then omitAt J.toIndex true 4 0 2 else False
            else
              if n < 1214 then
                if n < 1208 then
                  if n < 1205 then
                    if n < 1204 then
                      if n = 1203 then omitAt J.toIndex true 4 0 3 else False
                    else
                      if n = 1204 then omitAt J.toIndex true 4 0 4 else False
                  else
                    if n < 1206 then
                      if n = 1205 then omitAt J.toIndex true 4 0 5 else False
                    else
                      if n < 1207 then
                        if n = 1206 then omitAt J.toIndex true 4 0 6 else False
                      else
                        if n = 1207 then omitAt J.toIndex true 4 0 7 else False
                else
                  if n < 1211 then
                    if n < 1209 then
                      if n = 1208 then omitAt J.toIndex true 4 1 0 else False
                    else
                      if n < 1210 then
                        if n = 1209 then omitAt J.toIndex true 4 1 1 else False
                      else
                        if n = 1210 then omitAt J.toIndex true 4 1 2 else False
                  else
                    if n < 1212 then
                      if n = 1211 then omitAt J.toIndex true 4 1 3 else False
                    else
                      if n < 1213 then
                        if n = 1212 then omitAt J.toIndex true 4 1 4 else False
                      else
                        if n = 1213 then omitAt J.toIndex true 4 1 5 else False
              else
                if n < 1220 then
                  if n < 1217 then
                    if n < 1215 then
                      if n = 1214 then omitAt J.toIndex true 4 1 6 else False
                    else
                      if n < 1216 then
                        if n = 1215 then omitAt J.toIndex true 4 1 7 else False
                      else
                        if n = 1216 then omitAt J.toIndex true 4 2 0 else False
                  else
                    if n < 1218 then
                      if n = 1217 then omitAt J.toIndex true 4 2 1 else False
                    else
                      if n < 1219 then
                        if n = 1218 then omitAt J.toIndex true 4 2 2 else False
                      else
                        if n = 1219 then omitAt J.toIndex true 4 2 3 else False
                else
                  if n < 1223 then
                    if n < 1221 then
                      if n = 1220 then omitAt J.toIndex true 4 2 4 else False
                    else
                      if n < 1222 then
                        if n = 1221 then omitAt J.toIndex true 4 2 5 else False
                      else
                        if n = 1222 then omitAt J.toIndex true 4 2 6 else False
                  else
                    if n < 1224 then
                      if n = 1223 then omitAt J.toIndex true 4 2 7 else False
                    else
                      if n < 1225 then
                        if n = 1224 then omitAt J.toIndex true 4 3 0 else False
                      else
                        if n = 1225 then omitAt J.toIndex true 4 3 1 else False
          else
            if n < 1249 then
              if n < 1237 then
                if n < 1231 then
                  if n < 1228 then
                    if n < 1227 then
                      if n = 1226 then omitAt J.toIndex true 4 3 2 else False
                    else
                      if n = 1227 then omitAt J.toIndex true 4 3 3 else False
                  else
                    if n < 1229 then
                      if n = 1228 then omitAt J.toIndex true 4 3 4 else False
                    else
                      if n < 1230 then
                        if n = 1229 then omitAt J.toIndex true 4 3 5 else False
                      else
                        if n = 1230 then omitAt J.toIndex true 4 3 6 else False
                else
                  if n < 1234 then
                    if n < 1232 then
                      if n = 1231 then omitAt J.toIndex true 4 3 7 else False
                    else
                      if n < 1233 then
                        if n = 1232 then omitAt J.toIndex true 4 5 0 else False
                      else
                        if n = 1233 then omitAt J.toIndex true 4 5 1 else False
                  else
                    if n < 1235 then
                      if n = 1234 then omitAt J.toIndex true 4 5 2 else False
                    else
                      if n < 1236 then
                        if n = 1235 then omitAt J.toIndex true 4 5 3 else False
                      else
                        if n = 1236 then omitAt J.toIndex true 4 5 4 else False
              else
                if n < 1243 then
                  if n < 1240 then
                    if n < 1238 then
                      if n = 1237 then omitAt J.toIndex true 4 5 5 else False
                    else
                      if n < 1239 then
                        if n = 1238 then omitAt J.toIndex true 4 5 6 else False
                      else
                        if n = 1239 then omitAt J.toIndex true 4 5 7 else False
                  else
                    if n < 1241 then
                      if n = 1240 then omitAt J.toIndex true 4 6 0 else False
                    else
                      if n < 1242 then
                        if n = 1241 then omitAt J.toIndex true 4 6 1 else False
                      else
                        if n = 1242 then omitAt J.toIndex true 4 6 2 else False
                else
                  if n < 1246 then
                    if n < 1244 then
                      if n = 1243 then omitAt J.toIndex true 4 6 3 else False
                    else
                      if n < 1245 then
                        if n = 1244 then omitAt J.toIndex true 4 6 4 else False
                      else
                        if n = 1245 then omitAt J.toIndex true 4 6 5 else False
                  else
                    if n < 1247 then
                      if n = 1246 then omitAt J.toIndex true 4 6 6 else False
                    else
                      if n < 1248 then
                        if n = 1247 then omitAt J.toIndex true 4 6 7 else False
                      else
                        if n = 1248 then J.r true 5 = 0 else False
            else
              if n < 1260 then
                if n < 1254 then
                  if n < 1251 then
                    if n < 1250 then
                      if n = 1249 then J.r true 5 = 1 else False
                    else
                      if n = 1250 then J.r true 5 = 2 else False
                  else
                    if n < 1252 then
                      if n = 1251 then J.r true 5 = 3 else False
                    else
                      if n < 1253 then
                        if n = 1252 then J.r true 5 = 4 else False
                      else
                        if n = 1253 then J.r true 5 = 5 else False
                else
                  if n < 1257 then
                    if n < 1255 then
                      if n = 1254 then J.r true 5 = 6 else False
                    else
                      if n < 1256 then
                        if n = 1255 then J.r true 5 = 7 else False
                      else
                        if n = 1256 then ph J.toIndex true 5 0 else False
                  else
                    if n < 1258 then
                      if n = 1257 then ph J.toIndex true 5 1 else False
                    else
                      if n < 1259 then
                        if n = 1258 then ph J.toIndex true 5 2 else False
                      else
                        if n = 1259 then ph J.toIndex true 5 3 else False
              else
                if n < 1266 then
                  if n < 1263 then
                    if n < 1261 then
                      if n = 1260 then omitAt J.toIndex true 5 0 0 else False
                    else
                      if n < 1262 then
                        if n = 1261 then omitAt J.toIndex true 5 0 1 else False
                      else
                        if n = 1262 then omitAt J.toIndex true 5 0 2 else False
                  else
                    if n < 1264 then
                      if n = 1263 then omitAt J.toIndex true 5 0 3 else False
                    else
                      if n < 1265 then
                        if n = 1264 then omitAt J.toIndex true 5 0 4 else False
                      else
                        if n = 1265 then omitAt J.toIndex true 5 0 5 else False
                else
                  if n < 1269 then
                    if n < 1267 then
                      if n = 1266 then omitAt J.toIndex true 5 0 6 else False
                    else
                      if n < 1268 then
                        if n = 1267 then omitAt J.toIndex true 5 0 7 else False
                      else
                        if n = 1268 then omitAt J.toIndex true 5 1 0 else False
                  else
                    if n < 1270 then
                      if n = 1269 then omitAt J.toIndex true 5 1 1 else False
                    else
                      if n < 1271 then
                        if n = 1270 then omitAt J.toIndex true 5 1 2 else False
                      else
                        if n = 1271 then omitAt J.toIndex true 5 1 3 else False
      else
        if n < 1363 then
          if n < 1317 then
            if n < 1294 then
              if n < 1283 then
                if n < 1277 then
                  if n < 1274 then
                    if n < 1273 then
                      if n = 1272 then omitAt J.toIndex true 5 1 4 else False
                    else
                      if n = 1273 then omitAt J.toIndex true 5 1 5 else False
                  else
                    if n < 1275 then
                      if n = 1274 then omitAt J.toIndex true 5 1 6 else False
                    else
                      if n < 1276 then
                        if n = 1275 then omitAt J.toIndex true 5 1 7 else False
                      else
                        if n = 1276 then omitAt J.toIndex true 5 2 0 else False
                else
                  if n < 1280 then
                    if n < 1278 then
                      if n = 1277 then omitAt J.toIndex true 5 2 1 else False
                    else
                      if n < 1279 then
                        if n = 1278 then omitAt J.toIndex true 5 2 2 else False
                      else
                        if n = 1279 then omitAt J.toIndex true 5 2 3 else False
                  else
                    if n < 1281 then
                      if n = 1280 then omitAt J.toIndex true 5 2 4 else False
                    else
                      if n < 1282 then
                        if n = 1281 then omitAt J.toIndex true 5 2 5 else False
                      else
                        if n = 1282 then omitAt J.toIndex true 5 2 6 else False
              else
                if n < 1288 then
                  if n < 1285 then
                    if n < 1284 then
                      if n = 1283 then omitAt J.toIndex true 5 2 7 else False
                    else
                      if n = 1284 then omitAt J.toIndex true 5 3 0 else False
                  else
                    if n < 1286 then
                      if n = 1285 then omitAt J.toIndex true 5 3 1 else False
                    else
                      if n < 1287 then
                        if n = 1286 then omitAt J.toIndex true 5 3 2 else False
                      else
                        if n = 1287 then omitAt J.toIndex true 5 3 3 else False
                else
                  if n < 1291 then
                    if n < 1289 then
                      if n = 1288 then omitAt J.toIndex true 5 3 4 else False
                    else
                      if n < 1290 then
                        if n = 1289 then omitAt J.toIndex true 5 3 5 else False
                      else
                        if n = 1290 then omitAt J.toIndex true 5 3 6 else False
                  else
                    if n < 1292 then
                      if n = 1291 then omitAt J.toIndex true 5 3 7 else False
                    else
                      if n < 1293 then
                        if n = 1292 then omitAt J.toIndex true 5 4 0 else False
                      else
                        if n = 1293 then omitAt J.toIndex true 5 4 1 else False
            else
              if n < 1305 then
                if n < 1299 then
                  if n < 1296 then
                    if n < 1295 then
                      if n = 1294 then omitAt J.toIndex true 5 4 2 else False
                    else
                      if n = 1295 then omitAt J.toIndex true 5 4 3 else False
                  else
                    if n < 1297 then
                      if n = 1296 then omitAt J.toIndex true 5 4 4 else False
                    else
                      if n < 1298 then
                        if n = 1297 then omitAt J.toIndex true 5 4 5 else False
                      else
                        if n = 1298 then omitAt J.toIndex true 5 4 6 else False
                else
                  if n < 1302 then
                    if n < 1300 then
                      if n = 1299 then omitAt J.toIndex true 5 4 7 else False
                    else
                      if n < 1301 then
                        if n = 1300 then omitAt J.toIndex true 5 6 0 else False
                      else
                        if n = 1301 then omitAt J.toIndex true 5 6 1 else False
                  else
                    if n < 1303 then
                      if n = 1302 then omitAt J.toIndex true 5 6 2 else False
                    else
                      if n < 1304 then
                        if n = 1303 then omitAt J.toIndex true 5 6 3 else False
                      else
                        if n = 1304 then omitAt J.toIndex true 5 6 4 else False
              else
                if n < 1311 then
                  if n < 1308 then
                    if n < 1306 then
                      if n = 1305 then omitAt J.toIndex true 5 6 5 else False
                    else
                      if n < 1307 then
                        if n = 1306 then omitAt J.toIndex true 5 6 6 else False
                      else
                        if n = 1307 then omitAt J.toIndex true 5 6 7 else False
                  else
                    if n < 1309 then
                      if n = 1308 then J.r true 6 = 0 else False
                    else
                      if n < 1310 then
                        if n = 1309 then J.r true 6 = 1 else False
                      else
                        if n = 1310 then J.r true 6 = 2 else False
                else
                  if n < 1314 then
                    if n < 1312 then
                      if n = 1311 then J.r true 6 = 3 else False
                    else
                      if n < 1313 then
                        if n = 1312 then J.r true 6 = 4 else False
                      else
                        if n = 1313 then J.r true 6 = 5 else False
                  else
                    if n < 1315 then
                      if n = 1314 then J.r true 6 = 6 else False
                    else
                      if n < 1316 then
                        if n = 1315 then J.r true 6 = 7 else False
                      else
                        if n = 1316 then ph J.toIndex true 6 0 else False
          else
            if n < 1340 then
              if n < 1328 then
                if n < 1322 then
                  if n < 1319 then
                    if n < 1318 then
                      if n = 1317 then ph J.toIndex true 6 1 else False
                    else
                      if n = 1318 then ph J.toIndex true 6 2 else False
                  else
                    if n < 1320 then
                      if n = 1319 then ph J.toIndex true 6 3 else False
                    else
                      if n < 1321 then
                        if n = 1320 then targeted J.toIndex true 6 0 0 else False
                      else
                        if n = 1321 then targeted J.toIndex true 6 0 1 else False
                else
                  if n < 1325 then
                    if n < 1323 then
                      if n = 1322 then targeted J.toIndex true 6 0 2 else False
                    else
                      if n < 1324 then
                        if n = 1323 then targeted J.toIndex true 6 0 3 else False
                      else
                        if n = 1324 then targeted J.toIndex true 6 0 4 else False
                  else
                    if n < 1326 then
                      if n = 1325 then targeted J.toIndex true 6 0 5 else False
                    else
                      if n < 1327 then
                        if n = 1326 then targeted J.toIndex true 6 0 6 else False
                      else
                        if n = 1327 then targeted J.toIndex true 6 0 7 else False
              else
                if n < 1334 then
                  if n < 1331 then
                    if n < 1329 then
                      if n = 1328 then targeted J.toIndex true 6 1 0 else False
                    else
                      if n < 1330 then
                        if n = 1329 then targeted J.toIndex true 6 1 1 else False
                      else
                        if n = 1330 then targeted J.toIndex true 6 1 2 else False
                  else
                    if n < 1332 then
                      if n = 1331 then targeted J.toIndex true 6 1 3 else False
                    else
                      if n < 1333 then
                        if n = 1332 then targeted J.toIndex true 6 1 4 else False
                      else
                        if n = 1333 then targeted J.toIndex true 6 1 5 else False
                else
                  if n < 1337 then
                    if n < 1335 then
                      if n = 1334 then targeted J.toIndex true 6 1 6 else False
                    else
                      if n < 1336 then
                        if n = 1335 then targeted J.toIndex true 6 1 7 else False
                      else
                        if n = 1336 then targeted J.toIndex true 6 2 0 else False
                  else
                    if n < 1338 then
                      if n = 1337 then targeted J.toIndex true 6 2 1 else False
                    else
                      if n < 1339 then
                        if n = 1338 then targeted J.toIndex true 6 2 2 else False
                      else
                        if n = 1339 then targeted J.toIndex true 6 2 3 else False
            else
              if n < 1351 then
                if n < 1345 then
                  if n < 1342 then
                    if n < 1341 then
                      if n = 1340 then targeted J.toIndex true 6 2 4 else False
                    else
                      if n = 1341 then targeted J.toIndex true 6 2 5 else False
                  else
                    if n < 1343 then
                      if n = 1342 then targeted J.toIndex true 6 2 6 else False
                    else
                      if n < 1344 then
                        if n = 1343 then targeted J.toIndex true 6 2 7 else False
                      else
                        if n = 1344 then targeted J.toIndex true 6 3 0 else False
                else
                  if n < 1348 then
                    if n < 1346 then
                      if n = 1345 then targeted J.toIndex true 6 3 1 else False
                    else
                      if n < 1347 then
                        if n = 1346 then targeted J.toIndex true 6 3 2 else False
                      else
                        if n = 1347 then targeted J.toIndex true 6 3 3 else False
                  else
                    if n < 1349 then
                      if n = 1348 then targeted J.toIndex true 6 3 4 else False
                    else
                      if n < 1350 then
                        if n = 1349 then targeted J.toIndex true 6 3 5 else False
                      else
                        if n = 1350 then targeted J.toIndex true 6 3 6 else False
              else
                if n < 1357 then
                  if n < 1354 then
                    if n < 1352 then
                      if n = 1351 then targeted J.toIndex true 6 3 7 else False
                    else
                      if n < 1353 then
                        if n = 1352 then targeted J.toIndex true 6 4 0 else False
                      else
                        if n = 1353 then targeted J.toIndex true 6 4 1 else False
                  else
                    if n < 1355 then
                      if n = 1354 then targeted J.toIndex true 6 4 2 else False
                    else
                      if n < 1356 then
                        if n = 1355 then targeted J.toIndex true 6 4 3 else False
                      else
                        if n = 1356 then targeted J.toIndex true 6 4 4 else False
                else
                  if n < 1360 then
                    if n < 1358 then
                      if n = 1357 then targeted J.toIndex true 6 4 5 else False
                    else
                      if n < 1359 then
                        if n = 1358 then targeted J.toIndex true 6 4 6 else False
                      else
                        if n = 1359 then targeted J.toIndex true 6 4 7 else False
                  else
                    if n < 1361 then
                      if n = 1360 then targeted J.toIndex true 6 5 0 else False
                    else
                      if n < 1362 then
                        if n = 1361 then targeted J.toIndex true 6 5 1 else False
                      else
                        if n = 1362 then targeted J.toIndex true 6 5 2 else False
        else
          if n < 1408 then
            if n < 1385 then
              if n < 1374 then
                if n < 1368 then
                  if n < 1365 then
                    if n < 1364 then
                      if n = 1363 then targeted J.toIndex true 6 5 3 else False
                    else
                      if n = 1364 then targeted J.toIndex true 6 5 4 else False
                  else
                    if n < 1366 then
                      if n = 1365 then targeted J.toIndex true 6 5 5 else False
                    else
                      if n < 1367 then
                        if n = 1366 then targeted J.toIndex true 6 5 6 else False
                      else
                        if n = 1367 then targeted J.toIndex true 6 5 7 else False
                else
                  if n < 1371 then
                    if n < 1369 then
                      if n = 1368 then targeted J.toIndex true 6 6 0 else False
                    else
                      if n < 1370 then
                        if n = 1369 then targeted J.toIndex true 6 6 1 else False
                      else
                        if n = 1370 then targeted J.toIndex true 6 6 2 else False
                  else
                    if n < 1372 then
                      if n = 1371 then targeted J.toIndex true 6 6 3 else False
                    else
                      if n < 1373 then
                        if n = 1372 then targeted J.toIndex true 6 6 4 else False
                      else
                        if n = 1373 then targeted J.toIndex true 6 6 5 else False
              else
                if n < 1379 then
                  if n < 1376 then
                    if n < 1375 then
                      if n = 1374 then targeted J.toIndex true 6 6 6 else False
                    else
                      if n = 1375 then targeted J.toIndex true 6 6 7 else False
                  else
                    if n < 1377 then
                      if n = 1376 then targeted J.toIndex true 6 7 0 else False
                    else
                      if n < 1378 then
                        if n = 1377 then targeted J.toIndex true 6 7 1 else False
                      else
                        if n = 1378 then targeted J.toIndex true 6 7 2 else False
                else
                  if n < 1382 then
                    if n < 1380 then
                      if n = 1379 then targeted J.toIndex true 6 7 3 else False
                    else
                      if n < 1381 then
                        if n = 1380 then targeted J.toIndex true 6 7 4 else False
                      else
                        if n = 1381 then targeted J.toIndex true 6 7 5 else False
                  else
                    if n < 1383 then
                      if n = 1382 then targeted J.toIndex true 6 7 6 else False
                    else
                      if n < 1384 then
                        if n = 1383 then targeted J.toIndex true 6 7 7 else False
                      else
                        if n = 1384 then targeted J.toIndex true 6 8 0 else False
            else
              if n < 1396 then
                if n < 1390 then
                  if n < 1387 then
                    if n < 1386 then
                      if n = 1385 then targeted J.toIndex true 6 8 1 else False
                    else
                      if n = 1386 then targeted J.toIndex true 6 8 2 else False
                  else
                    if n < 1388 then
                      if n = 1387 then targeted J.toIndex true 6 8 3 else False
                    else
                      if n < 1389 then
                        if n = 1388 then targeted J.toIndex true 6 8 4 else False
                      else
                        if n = 1389 then targeted J.toIndex true 6 8 5 else False
                else
                  if n < 1393 then
                    if n < 1391 then
                      if n = 1390 then targeted J.toIndex true 6 8 6 else False
                    else
                      if n < 1392 then
                        if n = 1391 then targeted J.toIndex true 6 8 7 else False
                      else
                        if n = 1392 then targeted J.toIndex true 6 9 0 else False
                  else
                    if n < 1394 then
                      if n = 1393 then targeted J.toIndex true 6 9 1 else False
                    else
                      if n < 1395 then
                        if n = 1394 then targeted J.toIndex true 6 9 2 else False
                      else
                        if n = 1395 then targeted J.toIndex true 6 9 3 else False
              else
                if n < 1402 then
                  if n < 1399 then
                    if n < 1397 then
                      if n = 1396 then targeted J.toIndex true 6 9 4 else False
                    else
                      if n < 1398 then
                        if n = 1397 then targeted J.toIndex true 6 9 5 else False
                      else
                        if n = 1398 then targeted J.toIndex true 6 9 6 else False
                  else
                    if n < 1400 then
                      if n = 1399 then targeted J.toIndex true 6 9 7 else False
                    else
                      if n < 1401 then
                        if n = 1400 then own J.toIndex true 6 0 else False
                      else
                        if n = 1401 then omitAt J.toIndex true 6 0 0 else False
                else
                  if n < 1405 then
                    if n < 1403 then
                      if n = 1402 then omitAt J.toIndex true 6 0 1 else False
                    else
                      if n < 1404 then
                        if n = 1403 then omitAt J.toIndex true 6 0 2 else False
                      else
                        if n = 1404 then omitAt J.toIndex true 6 0 3 else False
                  else
                    if n < 1406 then
                      if n = 1405 then omitAt J.toIndex true 6 0 4 else False
                    else
                      if n < 1407 then
                        if n = 1406 then omitAt J.toIndex true 6 0 5 else False
                      else
                        if n = 1407 then omitAt J.toIndex true 6 0 6 else False
          else
            if n < 1431 then
              if n < 1419 then
                if n < 1413 then
                  if n < 1410 then
                    if n < 1409 then
                      if n = 1408 then omitAt J.toIndex true 6 0 7 else False
                    else
                      if n = 1409 then own J.toIndex true 6 1 else False
                  else
                    if n < 1411 then
                      if n = 1410 then omitAt J.toIndex true 6 1 0 else False
                    else
                      if n < 1412 then
                        if n = 1411 then omitAt J.toIndex true 6 1 1 else False
                      else
                        if n = 1412 then omitAt J.toIndex true 6 1 2 else False
                else
                  if n < 1416 then
                    if n < 1414 then
                      if n = 1413 then omitAt J.toIndex true 6 1 3 else False
                    else
                      if n < 1415 then
                        if n = 1414 then omitAt J.toIndex true 6 1 4 else False
                      else
                        if n = 1415 then omitAt J.toIndex true 6 1 5 else False
                  else
                    if n < 1417 then
                      if n = 1416 then omitAt J.toIndex true 6 1 6 else False
                    else
                      if n < 1418 then
                        if n = 1417 then omitAt J.toIndex true 6 1 7 else False
                      else
                        if n = 1418 then own J.toIndex true 6 2 else False
              else
                if n < 1425 then
                  if n < 1422 then
                    if n < 1420 then
                      if n = 1419 then omitAt J.toIndex true 6 2 0 else False
                    else
                      if n < 1421 then
                        if n = 1420 then omitAt J.toIndex true 6 2 1 else False
                      else
                        if n = 1421 then omitAt J.toIndex true 6 2 2 else False
                  else
                    if n < 1423 then
                      if n = 1422 then omitAt J.toIndex true 6 2 3 else False
                    else
                      if n < 1424 then
                        if n = 1423 then omitAt J.toIndex true 6 2 4 else False
                      else
                        if n = 1424 then omitAt J.toIndex true 6 2 5 else False
                else
                  if n < 1428 then
                    if n < 1426 then
                      if n = 1425 then omitAt J.toIndex true 6 2 6 else False
                    else
                      if n < 1427 then
                        if n = 1426 then omitAt J.toIndex true 6 2 7 else False
                      else
                        if n = 1427 then own J.toIndex true 6 3 else False
                  else
                    if n < 1429 then
                      if n = 1428 then omitAt J.toIndex true 6 3 0 else False
                    else
                      if n < 1430 then
                        if n = 1429 then omitAt J.toIndex true 6 3 1 else False
                      else
                        if n = 1430 then omitAt J.toIndex true 6 3 2 else False
            else
              if n < 1442 then
                if n < 1436 then
                  if n < 1433 then
                    if n < 1432 then
                      if n = 1431 then omitAt J.toIndex true 6 3 3 else False
                    else
                      if n = 1432 then omitAt J.toIndex true 6 3 4 else False
                  else
                    if n < 1434 then
                      if n = 1433 then omitAt J.toIndex true 6 3 5 else False
                    else
                      if n < 1435 then
                        if n = 1434 then omitAt J.toIndex true 6 3 6 else False
                      else
                        if n = 1435 then omitAt J.toIndex true 6 3 7 else False
                else
                  if n < 1439 then
                    if n < 1437 then
                      if n = 1436 then own J.toIndex true 6 4 else False
                    else
                      if n < 1438 then
                        if n = 1437 then omitAt J.toIndex true 6 4 0 else False
                      else
                        if n = 1438 then omitAt J.toIndex true 6 4 1 else False
                  else
                    if n < 1440 then
                      if n = 1439 then omitAt J.toIndex true 6 4 2 else False
                    else
                      if n < 1441 then
                        if n = 1440 then omitAt J.toIndex true 6 4 3 else False
                      else
                        if n = 1441 then omitAt J.toIndex true 6 4 4 else False
              else
                if n < 1448 then
                  if n < 1445 then
                    if n < 1443 then
                      if n = 1442 then omitAt J.toIndex true 6 4 5 else False
                    else
                      if n < 1444 then
                        if n = 1443 then omitAt J.toIndex true 6 4 6 else False
                      else
                        if n = 1444 then omitAt J.toIndex true 6 4 7 else False
                  else
                    if n < 1446 then
                      if n = 1445 then own J.toIndex true 6 5 else False
                    else
                      if n < 1447 then
                        if n = 1446 then omitAt J.toIndex true 6 5 0 else False
                      else
                        if n = 1447 then omitAt J.toIndex true 6 5 1 else False
                else
                  if n < 1451 then
                    if n < 1449 then
                      if n = 1448 then omitAt J.toIndex true 6 5 2 else False
                    else
                      if n < 1450 then
                        if n = 1449 then omitAt J.toIndex true 6 5 3 else False
                      else
                        if n = 1450 then omitAt J.toIndex true 6 5 4 else False
                  else
                    if n < 1452 then
                      if n = 1451 then omitAt J.toIndex true 6 5 5 else False
                    else
                      if n < 1453 then
                        if n = 1452 then omitAt J.toIndex true 6 5 6 else False
                      else
                        if n = 1453 then omitAt J.toIndex true 6 5 7 else False
theorem cutP {P0 : Prop} (bad : ¬ P0 → False) : P0 := by
  classical
  exact if a0 : ¬ P0 then (False.elim (bad a0)) else (let z := a0; (Classical.byContradiction (fun n => z n)))

theorem cutPPPP {P0 P1 P2 P3 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → False) : P0 ∨ P1 ∨ P2 ∨ P3 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (False.elim (bad a0 a1 a2 a3)) else (let z := a3; (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPP {P0 P1 P2 P3 P4 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (False.elim (bad a0 a1 a2 a3 a4)) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPPP {P0 P1 P2 P3 P4 P5 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPPPPP {P0 P1 P2 P3 P4 P5 P6 P7 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → ¬ P6 → ¬ P7 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ P6 ∨ P7 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : ¬ P6 then (if a7 : ¬ P7 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7)) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPPPPPP {P0 P1 P2 P3 P4 P5 P6 P7 P8 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → ¬ P6 → ¬ P7 → ¬ P8 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ P6 ∨ P7 ∨ P8 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : ¬ P6 then (if a7 : ¬ P7 then (if a8 : ¬ P8 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7 a8)) else (let z := a8; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))))))))) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutN {P0 : Prop} (bad : P0 → False) : ¬ P0 := by
  classical
  exact if a0 : P0 then (False.elim (bad a0)) else (let z := a0; z)

theorem cutNP {P0 P1 : Prop} (bad : P0 → ¬ P1 → False) : ¬ P0 ∨ P1 := by
  classical
  exact if a0 : P0 then (if a1 : ¬ P1 then (False.elim (bad a0 a1)) else (let z := a1; (Or.inr (Classical.byContradiction (fun n => z n))))) else (let z := a0; (Or.inl z))

theorem cutNPPPPP {P0 P1 P2 P3 P4 P5 : Prop} (bad : P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → False) : ¬ P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 := by
  classical
  exact if a0 : P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl z))

theorem cutNPPPPPPPP {P0 P1 P2 P3 P4 P5 P6 P7 P8 : Prop} (bad : P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → ¬ P6 → ¬ P7 → ¬ P8 → False) : ¬ P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ P6 ∨ P7 ∨ P8 := by
  classical
  exact if a0 : P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : ¬ P6 then (if a7 : ¬ P7 then (if a8 : ¬ P8 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7 a8)) else (let z := a8; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))))))))) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl z))

theorem cutNN {P0 P1 : Prop} (bad : P0 → P1 → False) : ¬ P0 ∨ ¬ P1 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (False.elim (bad a0 a1)) else (let z := a1; (Or.inr z))) else (let z := a0; (Or.inl z))

theorem cutNNP {P0 P1 P2 : Prop} (bad : P0 → P1 → ¬ P2 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (False.elim (bad a0 a1 a2)) else (let z := a2; (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNN {P0 P1 P2 P3 : Prop} (bad : P0 → P1 → P2 → P3 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (False.elim (bad a0 a1 a2 a3)) else (let z := a3; (Or.inr (Or.inr (Or.inr z))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))
theorem selected {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨6,4,1⟩ : Shape)) (d p r) (hp : p < (⟨6,4,1⟩ : Shape).n d) (h : J.r d p = r) : loc J.toIndex d p r := h ▸ J.localizes d p hp
theorem none0 {P : Nat → Prop} (some : ∃ r, (⟨6,4,1⟩ : Shape).allowed false r ∧ P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) (h4 : ¬P 8) : False := by
  obtain ⟨r,ok,yes⟩ := some
  change r < 4 ∨ (8 ≤ r ∧ r < 9) at ok
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> contradiction
theorem none1 {P : Nat → Prop} (some : ∃ r, (⟨6,4,1⟩ : Shape).allowed true r ∧ P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) (h4 : ¬P 4) (h5 : ¬P 5) (h6 : ¬P 6) (h7 : ¬P 7) : False := by
  obtain ⟨r,ok,yes⟩ := some
  change r < 4 ∨ (4 ≤ r ∧ r < 8) at ok
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
theorem none2 {P : Nat → Prop} (some : ∃ r < 4, P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) : False := by
  obtain ⟨r,ok,yes⟩ := some
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> contradiction

end Cached8101.MT641Trace
