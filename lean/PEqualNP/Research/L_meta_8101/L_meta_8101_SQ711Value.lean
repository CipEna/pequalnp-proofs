import PEqualNP.Research.L_meta_8101.L_meta_8101_CorePairSevenSquarePurity
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711TraceInput
namespace Cached8101.SQ711Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
def value {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨7,1,1⟩ : Shape)) (n : Nat) : Prop :=
  if n < 573 then
    if n < 287 then
      if n < 144 then
        if n < 72 then
          if n < 36 then
            if n < 18 then
              if n < 9 then
                if n < 5 then
                  if n < 3 then
                    if n < 2 then
                      if n = 1 then edge J.toIndex 0 0 else False
                    else
                      if n = 2 then edge J.toIndex 0 1 else False
                  else
                    if n < 4 then
                      if n = 3 then edge J.toIndex 1 0 else False
                    else
                      if n = 4 then edge J.toIndex 1 1 else False
                else
                  if n < 7 then
                    if n < 6 then
                      if n = 5 then edge J.toIndex 0 2 else False
                    else
                      if n = 6 then edge J.toIndex 1 2 else False
                  else
                    if n < 8 then
                      if n = 7 then edge J.toIndex 0 3 else False
                    else
                      if n = 8 then edge J.toIndex 1 3 else False
              else
                if n < 13 then
                  if n < 11 then
                    if n < 10 then
                      if n = 9 then edge J.toIndex 0 4 else False
                    else
                      if n = 10 then edge J.toIndex 1 4 else False
                  else
                    if n < 12 then
                      if n = 11 then edge J.toIndex 0 5 else False
                    else
                      if n = 12 then edge J.toIndex 1 5 else False
                else
                  if n < 15 then
                    if n < 14 then
                      if n = 13 then edge J.toIndex 0 6 else False
                    else
                      if n = 14 then edge J.toIndex 1 6 else False
                  else
                    if n < 16 then
                      if n = 15 then edge J.toIndex 0 7 else False
                    else
                      if n < 17 then
                        if n = 16 then edge J.toIndex 1 7 else False
                      else
                        if n = 17 then edge J.toIndex 2 0 else False
            else
              if n < 27 then
                if n < 22 then
                  if n < 20 then
                    if n < 19 then
                      if n = 18 then edge J.toIndex 2 1 else False
                    else
                      if n = 19 then edge J.toIndex 2 2 else False
                  else
                    if n < 21 then
                      if n = 20 then edge J.toIndex 2 3 else False
                    else
                      if n = 21 then edge J.toIndex 2 4 else False
                else
                  if n < 24 then
                    if n < 23 then
                      if n = 22 then edge J.toIndex 2 5 else False
                    else
                      if n = 23 then edge J.toIndex 2 6 else False
                  else
                    if n < 25 then
                      if n = 24 then edge J.toIndex 2 7 else False
                    else
                      if n < 26 then
                        if n = 25 then edge J.toIndex 3 0 else False
                      else
                        if n = 26 then edge J.toIndex 3 1 else False
              else
                if n < 31 then
                  if n < 29 then
                    if n < 28 then
                      if n = 27 then edge J.toIndex 3 2 else False
                    else
                      if n = 28 then edge J.toIndex 3 3 else False
                  else
                    if n < 30 then
                      if n = 29 then edge J.toIndex 3 4 else False
                    else
                      if n = 30 then edge J.toIndex 3 5 else False
                else
                  if n < 33 then
                    if n < 32 then
                      if n = 31 then edge J.toIndex 3 6 else False
                    else
                      if n = 32 then edge J.toIndex 3 7 else False
                  else
                    if n < 34 then
                      if n = 33 then edge J.toIndex 4 0 else False
                    else
                      if n < 35 then
                        if n = 34 then edge J.toIndex 4 1 else False
                      else
                        if n = 35 then edge J.toIndex 4 2 else False
          else
            if n < 54 then
              if n < 45 then
                if n < 40 then
                  if n < 38 then
                    if n < 37 then
                      if n = 36 then edge J.toIndex 4 3 else False
                    else
                      if n = 37 then edge J.toIndex 4 4 else False
                  else
                    if n < 39 then
                      if n = 38 then edge J.toIndex 4 5 else False
                    else
                      if n = 39 then edge J.toIndex 4 6 else False
                else
                  if n < 42 then
                    if n < 41 then
                      if n = 40 then edge J.toIndex 4 7 else False
                    else
                      if n = 41 then edge J.toIndex 5 0 else False
                  else
                    if n < 43 then
                      if n = 42 then edge J.toIndex 5 1 else False
                    else
                      if n < 44 then
                        if n = 43 then edge J.toIndex 5 2 else False
                      else
                        if n = 44 then edge J.toIndex 5 3 else False
              else
                if n < 49 then
                  if n < 47 then
                    if n < 46 then
                      if n = 45 then edge J.toIndex 5 4 else False
                    else
                      if n = 46 then edge J.toIndex 5 5 else False
                  else
                    if n < 48 then
                      if n = 47 then edge J.toIndex 5 6 else False
                    else
                      if n = 48 then edge J.toIndex 5 7 else False
                else
                  if n < 51 then
                    if n < 50 then
                      if n = 49 then edge J.toIndex 6 0 else False
                    else
                      if n = 50 then edge J.toIndex 6 1 else False
                  else
                    if n < 52 then
                      if n = 51 then edge J.toIndex 6 2 else False
                    else
                      if n < 53 then
                        if n = 52 then edge J.toIndex 6 3 else False
                      else
                        if n = 53 then edge J.toIndex 6 4 else False
            else
              if n < 63 then
                if n < 58 then
                  if n < 56 then
                    if n < 55 then
                      if n = 54 then edge J.toIndex 6 5 else False
                    else
                      if n = 55 then edge J.toIndex 6 6 else False
                  else
                    if n < 57 then
                      if n = 56 then edge J.toIndex 6 7 else False
                    else
                      if n = 57 then edge J.toIndex 7 0 else False
                else
                  if n < 60 then
                    if n < 59 then
                      if n = 58 then edge J.toIndex 7 1 else False
                    else
                      if n = 59 then edge J.toIndex 7 2 else False
                  else
                    if n < 61 then
                      if n = 60 then edge J.toIndex 7 3 else False
                    else
                      if n < 62 then
                        if n = 61 then edge J.toIndex 7 4 else False
                      else
                        if n = 62 then edge J.toIndex 7 5 else False
              else
                if n < 67 then
                  if n < 65 then
                    if n < 64 then
                      if n = 63 then edge J.toIndex 7 6 else False
                    else
                      if n = 64 then edge J.toIndex 7 7 else False
                  else
                    if n < 66 then
                      if n = 65 then g J.toIndex false 0 5 else False
                    else
                      if n = 66 then g J.toIndex false 1 5 else False
                else
                  if n < 69 then
                    if n < 68 then
                      if n = 67 then g J.toIndex false 2 5 else False
                    else
                      if n = 68 then g J.toIndex false 3 5 else False
                  else
                    if n < 70 then
                      if n = 69 then g J.toIndex false 4 5 else False
                    else
                      if n < 71 then
                        if n = 70 then g J.toIndex false 5 5 else False
                      else
                        if n = 71 then g J.toIndex false 6 5 else False
        else
          if n < 108 then
            if n < 90 then
              if n < 81 then
                if n < 76 then
                  if n < 74 then
                    if n < 73 then
                      if n = 72 then g J.toIndex false 7 5 else False
                    else
                      if n = 73 then g J.toIndex false 0 1 else False
                  else
                    if n < 75 then
                      if n = 74 then J.r false 0 = 0 else False
                    else
                      if n = 75 then J.r false 0 = 1 else False
                else
                  if n < 78 then
                    if n < 77 then
                      if n = 76 then J.r false 0 = 2 else False
                    else
                      if n = 77 then J.r false 0 = 3 else False
                  else
                    if n < 79 then
                      if n = 78 then J.r false 0 = 4 else False
                    else
                      if n < 80 then
                        if n = 79 then J.r false 0 = 6 else False
                      else
                        if n = 80 then g J.toIndex false 0 0 else False
              else
                if n < 85 then
                  if n < 83 then
                    if n < 82 then
                      if n = 81 then g J.toIndex false 0 2 else False
                    else
                      if n = 82 then g J.toIndex false 0 3 else False
                  else
                    if n < 84 then
                      if n = 83 then g J.toIndex false 0 4 else False
                    else
                      if n = 84 then g J.toIndex false 0 6 else False
                else
                  if n < 87 then
                    if n < 86 then
                      if n = 85 then ph J.toIndex false 0 0 else False
                    else
                      if n = 86 then ph J.toIndex false 0 1 else False
                  else
                    if n < 88 then
                      if n = 87 then ph J.toIndex false 0 2 else False
                    else
                      if n < 89 then
                        if n = 88 then ph J.toIndex false 0 3 else False
                      else
                        if n = 89 then ph J.toIndex false 0 4 else False
            else
              if n < 99 then
                if n < 94 then
                  if n < 92 then
                    if n < 91 then
                      if n = 90 then pure J.toIndex false 0 else False
                    else
                      if n = 91 then pure J.toIndex false 1 else False
                  else
                    if n < 93 then
                      if n = 92 then pure J.toIndex false 2 else False
                    else
                      if n = 93 then pure J.toIndex false 3 else False
                else
                  if n < 96 then
                    if n < 95 then
                      if n = 94 then pure J.toIndex false 4 else False
                    else
                      if n = 95 then g J.toIndex true 0 0 else False
                  else
                    if n < 97 then
                      if n = 96 then g J.toIndex false 1 0 else False
                    else
                      if n < 98 then
                        if n = 97 then g J.toIndex false 2 0 else False
                      else
                        if n = 98 then g J.toIndex false 3 0 else False
              else
                if n < 103 then
                  if n < 101 then
                    if n < 100 then
                      if n = 99 then g J.toIndex false 4 0 else False
                    else
                      if n = 100 then g J.toIndex false 5 0 else False
                  else
                    if n < 102 then
                      if n = 101 then g J.toIndex false 6 0 else False
                    else
                      if n = 102 then g J.toIndex false 7 0 else False
                else
                  if n < 105 then
                    if n < 104 then
                      if n = 103 then g J.toIndex true 0 1 else False
                    else
                      if n = 104 then g J.toIndex false 1 1 else False
                  else
                    if n < 106 then
                      if n = 105 then g J.toIndex false 2 1 else False
                    else
                      if n < 107 then
                        if n = 106 then g J.toIndex false 3 1 else False
                      else
                        if n = 107 then g J.toIndex false 4 1 else False
          else
            if n < 126 then
              if n < 117 then
                if n < 112 then
                  if n < 110 then
                    if n < 109 then
                      if n = 108 then g J.toIndex false 5 1 else False
                    else
                      if n = 109 then g J.toIndex false 6 1 else False
                  else
                    if n < 111 then
                      if n = 110 then g J.toIndex false 7 1 else False
                    else
                      if n = 111 then g J.toIndex true 0 2 else False
                else
                  if n < 114 then
                    if n < 113 then
                      if n = 112 then g J.toIndex false 1 2 else False
                    else
                      if n = 113 then g J.toIndex false 2 2 else False
                  else
                    if n < 115 then
                      if n = 114 then g J.toIndex false 3 2 else False
                    else
                      if n < 116 then
                        if n = 115 then g J.toIndex false 4 2 else False
                      else
                        if n = 116 then g J.toIndex false 5 2 else False
              else
                if n < 121 then
                  if n < 119 then
                    if n < 118 then
                      if n = 117 then g J.toIndex false 6 2 else False
                    else
                      if n = 118 then g J.toIndex false 7 2 else False
                  else
                    if n < 120 then
                      if n = 119 then g J.toIndex true 0 3 else False
                    else
                      if n = 120 then g J.toIndex false 1 3 else False
                else
                  if n < 123 then
                    if n < 122 then
                      if n = 121 then g J.toIndex false 2 3 else False
                    else
                      if n = 122 then g J.toIndex false 3 3 else False
                  else
                    if n < 124 then
                      if n = 123 then g J.toIndex false 4 3 else False
                    else
                      if n < 125 then
                        if n = 124 then g J.toIndex false 5 3 else False
                      else
                        if n = 125 then g J.toIndex false 6 3 else False
            else
              if n < 135 then
                if n < 130 then
                  if n < 128 then
                    if n < 127 then
                      if n = 126 then g J.toIndex false 7 3 else False
                    else
                      if n = 127 then g J.toIndex true 0 4 else False
                  else
                    if n < 129 then
                      if n = 128 then g J.toIndex false 1 4 else False
                    else
                      if n = 129 then g J.toIndex false 2 4 else False
                else
                  if n < 132 then
                    if n < 131 then
                      if n = 130 then g J.toIndex false 3 4 else False
                    else
                      if n = 131 then g J.toIndex false 4 4 else False
                  else
                    if n < 133 then
                      if n = 132 then g J.toIndex false 5 4 else False
                    else
                      if n < 134 then
                        if n = 133 then g J.toIndex false 6 4 else False
                      else
                        if n = 134 then g J.toIndex false 7 4 else False
              else
                if n < 139 then
                  if n < 137 then
                    if n < 136 then
                      if n = 135 then g J.toIndex true 0 6 else False
                    else
                      if n = 136 then g J.toIndex false 1 6 else False
                  else
                    if n < 138 then
                      if n = 137 then g J.toIndex false 2 6 else False
                    else
                      if n = 138 then g J.toIndex false 3 6 else False
                else
                  if n < 141 then
                    if n < 140 then
                      if n = 139 then g J.toIndex false 4 6 else False
                    else
                      if n = 140 then g J.toIndex false 5 6 else False
                  else
                    if n < 142 then
                      if n = 141 then g J.toIndex false 6 6 else False
                    else
                      if n < 143 then
                        if n = 142 then g J.toIndex false 7 6 else False
                      else
                        if n = 143 then omitAt J.toIndex false 0 1 0 else False
      else
        if n < 215 then
          if n < 179 then
            if n < 161 then
              if n < 152 then
                if n < 148 then
                  if n < 146 then
                    if n < 145 then
                      if n = 144 then g J.toIndex true 1 0 else False
                    else
                      if n = 145 then g J.toIndex true 2 0 else False
                  else
                    if n < 147 then
                      if n = 146 then g J.toIndex true 3 0 else False
                    else
                      if n = 147 then g J.toIndex true 4 0 else False
                else
                  if n < 150 then
                    if n < 149 then
                      if n = 148 then g J.toIndex true 5 0 else False
                    else
                      if n = 149 then g J.toIndex true 6 0 else False
                  else
                    if n < 151 then
                      if n = 150 then g J.toIndex true 7 0 else False
                    else
                      if n = 151 then omitAt J.toIndex false 0 1 1 else False
              else
                if n < 156 then
                  if n < 154 then
                    if n < 153 then
                      if n = 152 then g J.toIndex true 1 1 else False
                    else
                      if n = 153 then g J.toIndex true 2 1 else False
                  else
                    if n < 155 then
                      if n = 154 then g J.toIndex true 3 1 else False
                    else
                      if n = 155 then g J.toIndex true 4 1 else False
                else
                  if n < 158 then
                    if n < 157 then
                      if n = 156 then g J.toIndex true 5 1 else False
                    else
                      if n = 157 then g J.toIndex true 6 1 else False
                  else
                    if n < 159 then
                      if n = 158 then g J.toIndex true 7 1 else False
                    else
                      if n < 160 then
                        if n = 159 then omitAt J.toIndex false 0 1 2 else False
                      else
                        if n = 160 then g J.toIndex true 1 2 else False
            else
              if n < 170 then
                if n < 165 then
                  if n < 163 then
                    if n < 162 then
                      if n = 161 then g J.toIndex true 2 2 else False
                    else
                      if n = 162 then g J.toIndex true 3 2 else False
                  else
                    if n < 164 then
                      if n = 163 then g J.toIndex true 4 2 else False
                    else
                      if n = 164 then g J.toIndex true 5 2 else False
                else
                  if n < 167 then
                    if n < 166 then
                      if n = 165 then g J.toIndex true 6 2 else False
                    else
                      if n = 166 then g J.toIndex true 7 2 else False
                  else
                    if n < 168 then
                      if n = 167 then omitAt J.toIndex false 0 1 3 else False
                    else
                      if n < 169 then
                        if n = 168 then g J.toIndex true 1 3 else False
                      else
                        if n = 169 then g J.toIndex true 2 3 else False
              else
                if n < 174 then
                  if n < 172 then
                    if n < 171 then
                      if n = 170 then g J.toIndex true 3 3 else False
                    else
                      if n = 171 then g J.toIndex true 4 3 else False
                  else
                    if n < 173 then
                      if n = 172 then g J.toIndex true 5 3 else False
                    else
                      if n = 173 then g J.toIndex true 6 3 else False
                else
                  if n < 176 then
                    if n < 175 then
                      if n = 174 then g J.toIndex true 7 3 else False
                    else
                      if n = 175 then omitAt J.toIndex false 0 1 4 else False
                  else
                    if n < 177 then
                      if n = 176 then g J.toIndex true 1 4 else False
                    else
                      if n < 178 then
                        if n = 177 then g J.toIndex true 2 4 else False
                      else
                        if n = 178 then g J.toIndex true 3 4 else False
          else
            if n < 197 then
              if n < 188 then
                if n < 183 then
                  if n < 181 then
                    if n < 180 then
                      if n = 179 then g J.toIndex true 4 4 else False
                    else
                      if n = 180 then g J.toIndex true 5 4 else False
                  else
                    if n < 182 then
                      if n = 181 then g J.toIndex true 6 4 else False
                    else
                      if n = 182 then g J.toIndex true 7 4 else False
                else
                  if n < 185 then
                    if n < 184 then
                      if n = 183 then omitAt J.toIndex false 0 1 6 else False
                    else
                      if n = 184 then g J.toIndex true 1 6 else False
                  else
                    if n < 186 then
                      if n = 185 then g J.toIndex true 2 6 else False
                    else
                      if n < 187 then
                        if n = 186 then g J.toIndex true 3 6 else False
                      else
                        if n = 187 then g J.toIndex true 4 6 else False
              else
                if n < 192 then
                  if n < 190 then
                    if n < 189 then
                      if n = 188 then g J.toIndex true 5 6 else False
                    else
                      if n = 189 then g J.toIndex true 6 6 else False
                  else
                    if n < 191 then
                      if n = 190 then g J.toIndex true 7 6 else False
                    else
                      if n = 191 then omitAt J.toIndex false 0 2 0 else False
                else
                  if n < 194 then
                    if n < 193 then
                      if n = 192 then omitAt J.toIndex false 0 2 1 else False
                    else
                      if n = 193 then omitAt J.toIndex false 0 2 2 else False
                  else
                    if n < 195 then
                      if n = 194 then omitAt J.toIndex false 0 2 3 else False
                    else
                      if n < 196 then
                        if n = 195 then omitAt J.toIndex false 0 2 4 else False
                      else
                        if n = 196 then omitAt J.toIndex false 0 2 6 else False
            else
              if n < 206 then
                if n < 201 then
                  if n < 199 then
                    if n < 198 then
                      if n = 197 then omitAt J.toIndex false 0 3 0 else False
                    else
                      if n = 198 then omitAt J.toIndex false 0 3 1 else False
                  else
                    if n < 200 then
                      if n = 199 then omitAt J.toIndex false 0 3 2 else False
                    else
                      if n = 200 then omitAt J.toIndex false 0 3 3 else False
                else
                  if n < 203 then
                    if n < 202 then
                      if n = 201 then omitAt J.toIndex false 0 3 4 else False
                    else
                      if n = 202 then omitAt J.toIndex false 0 3 6 else False
                  else
                    if n < 204 then
                      if n = 203 then omitAt J.toIndex false 0 4 0 else False
                    else
                      if n < 205 then
                        if n = 204 then omitAt J.toIndex false 0 4 1 else False
                      else
                        if n = 205 then omitAt J.toIndex false 0 4 2 else False
              else
                if n < 210 then
                  if n < 208 then
                    if n < 207 then
                      if n = 206 then omitAt J.toIndex false 0 4 3 else False
                    else
                      if n = 207 then omitAt J.toIndex false 0 4 4 else False
                  else
                    if n < 209 then
                      if n = 208 then omitAt J.toIndex false 0 4 6 else False
                    else
                      if n = 209 then omitAt J.toIndex false 0 5 0 else False
                else
                  if n < 212 then
                    if n < 211 then
                      if n = 210 then omitAt J.toIndex false 0 5 1 else False
                    else
                      if n = 211 then omitAt J.toIndex false 0 5 2 else False
                  else
                    if n < 213 then
                      if n = 212 then omitAt J.toIndex false 0 5 3 else False
                    else
                      if n < 214 then
                        if n = 213 then omitAt J.toIndex false 0 5 4 else False
                      else
                        if n = 214 then omitAt J.toIndex false 0 5 6 else False
        else
          if n < 251 then
            if n < 233 then
              if n < 224 then
                if n < 219 then
                  if n < 217 then
                    if n < 216 then
                      if n = 215 then omitAt J.toIndex false 0 6 0 else False
                    else
                      if n = 216 then omitAt J.toIndex false 0 6 1 else False
                  else
                    if n < 218 then
                      if n = 217 then omitAt J.toIndex false 0 6 2 else False
                    else
                      if n = 218 then omitAt J.toIndex false 0 6 3 else False
                else
                  if n < 221 then
                    if n < 220 then
                      if n = 219 then omitAt J.toIndex false 0 6 4 else False
                    else
                      if n = 220 then omitAt J.toIndex false 0 6 6 else False
                  else
                    if n < 222 then
                      if n = 221 then omitAt J.toIndex false 0 7 0 else False
                    else
                      if n < 223 then
                        if n = 222 then omitAt J.toIndex false 0 7 1 else False
                      else
                        if n = 223 then omitAt J.toIndex false 0 7 2 else False
              else
                if n < 228 then
                  if n < 226 then
                    if n < 225 then
                      if n = 224 then omitAt J.toIndex false 0 7 3 else False
                    else
                      if n = 225 then omitAt J.toIndex false 0 7 4 else False
                  else
                    if n < 227 then
                      if n = 226 then omitAt J.toIndex false 0 7 6 else False
                    else
                      if n = 227 then J.r false 1 = 0 else False
                else
                  if n < 230 then
                    if n < 229 then
                      if n = 228 then J.r false 1 = 1 else False
                    else
                      if n = 229 then J.r false 1 = 2 else False
                  else
                    if n < 231 then
                      if n = 230 then J.r false 1 = 3 else False
                    else
                      if n < 232 then
                        if n = 231 then J.r false 1 = 4 else False
                      else
                        if n = 232 then J.r false 1 = 6 else False
            else
              if n < 242 then
                if n < 237 then
                  if n < 235 then
                    if n < 234 then
                      if n = 233 then ph J.toIndex false 1 0 else False
                    else
                      if n = 234 then ph J.toIndex false 1 1 else False
                  else
                    if n < 236 then
                      if n = 235 then ph J.toIndex false 1 2 else False
                    else
                      if n = 236 then ph J.toIndex false 1 3 else False
                else
                  if n < 239 then
                    if n < 238 then
                      if n = 237 then ph J.toIndex false 1 4 else False
                    else
                      if n = 238 then omitAt J.toIndex false 1 0 0 else False
                  else
                    if n < 240 then
                      if n = 239 then omitAt J.toIndex false 1 0 1 else False
                    else
                      if n < 241 then
                        if n = 240 then omitAt J.toIndex false 1 0 2 else False
                      else
                        if n = 241 then omitAt J.toIndex false 1 0 3 else False
              else
                if n < 246 then
                  if n < 244 then
                    if n < 243 then
                      if n = 242 then omitAt J.toIndex false 1 0 4 else False
                    else
                      if n = 243 then omitAt J.toIndex false 1 0 6 else False
                  else
                    if n < 245 then
                      if n = 244 then omitAt J.toIndex false 1 2 0 else False
                    else
                      if n = 245 then omitAt J.toIndex false 1 2 1 else False
                else
                  if n < 248 then
                    if n < 247 then
                      if n = 246 then omitAt J.toIndex false 1 2 2 else False
                    else
                      if n = 247 then omitAt J.toIndex false 1 2 3 else False
                  else
                    if n < 249 then
                      if n = 248 then omitAt J.toIndex false 1 2 4 else False
                    else
                      if n < 250 then
                        if n = 249 then omitAt J.toIndex false 1 2 6 else False
                      else
                        if n = 250 then omitAt J.toIndex false 1 3 0 else False
          else
            if n < 269 then
              if n < 260 then
                if n < 255 then
                  if n < 253 then
                    if n < 252 then
                      if n = 251 then omitAt J.toIndex false 1 3 1 else False
                    else
                      if n = 252 then omitAt J.toIndex false 1 3 2 else False
                  else
                    if n < 254 then
                      if n = 253 then omitAt J.toIndex false 1 3 3 else False
                    else
                      if n = 254 then omitAt J.toIndex false 1 3 4 else False
                else
                  if n < 257 then
                    if n < 256 then
                      if n = 255 then omitAt J.toIndex false 1 3 6 else False
                    else
                      if n = 256 then omitAt J.toIndex false 1 4 0 else False
                  else
                    if n < 258 then
                      if n = 257 then omitAt J.toIndex false 1 4 1 else False
                    else
                      if n < 259 then
                        if n = 258 then omitAt J.toIndex false 1 4 2 else False
                      else
                        if n = 259 then omitAt J.toIndex false 1 4 3 else False
              else
                if n < 264 then
                  if n < 262 then
                    if n < 261 then
                      if n = 260 then omitAt J.toIndex false 1 4 4 else False
                    else
                      if n = 261 then omitAt J.toIndex false 1 4 6 else False
                  else
                    if n < 263 then
                      if n = 262 then omitAt J.toIndex false 1 5 0 else False
                    else
                      if n = 263 then omitAt J.toIndex false 1 5 1 else False
                else
                  if n < 266 then
                    if n < 265 then
                      if n = 264 then omitAt J.toIndex false 1 5 2 else False
                    else
                      if n = 265 then omitAt J.toIndex false 1 5 3 else False
                  else
                    if n < 267 then
                      if n = 266 then omitAt J.toIndex false 1 5 4 else False
                    else
                      if n < 268 then
                        if n = 267 then omitAt J.toIndex false 1 5 6 else False
                      else
                        if n = 268 then omitAt J.toIndex false 1 6 0 else False
            else
              if n < 278 then
                if n < 273 then
                  if n < 271 then
                    if n < 270 then
                      if n = 269 then omitAt J.toIndex false 1 6 1 else False
                    else
                      if n = 270 then omitAt J.toIndex false 1 6 2 else False
                  else
                    if n < 272 then
                      if n = 271 then omitAt J.toIndex false 1 6 3 else False
                    else
                      if n = 272 then omitAt J.toIndex false 1 6 4 else False
                else
                  if n < 275 then
                    if n < 274 then
                      if n = 273 then omitAt J.toIndex false 1 6 6 else False
                    else
                      if n = 274 then omitAt J.toIndex false 1 7 0 else False
                  else
                    if n < 276 then
                      if n = 275 then omitAt J.toIndex false 1 7 1 else False
                    else
                      if n < 277 then
                        if n = 276 then omitAt J.toIndex false 1 7 2 else False
                      else
                        if n = 277 then omitAt J.toIndex false 1 7 3 else False
              else
                if n < 282 then
                  if n < 280 then
                    if n < 279 then
                      if n = 278 then omitAt J.toIndex false 1 7 4 else False
                    else
                      if n = 279 then omitAt J.toIndex false 1 7 6 else False
                  else
                    if n < 281 then
                      if n = 280 then J.r false 2 = 0 else False
                    else
                      if n = 281 then J.r false 2 = 1 else False
                else
                  if n < 284 then
                    if n < 283 then
                      if n = 282 then J.r false 2 = 2 else False
                    else
                      if n = 283 then J.r false 2 = 3 else False
                  else
                    if n < 285 then
                      if n = 284 then J.r false 2 = 4 else False
                    else
                      if n < 286 then
                        if n = 285 then J.r false 2 = 6 else False
                      else
                        if n = 286 then ph J.toIndex false 2 0 else False
    else
      if n < 430 then
        if n < 358 then
          if n < 322 then
            if n < 304 then
              if n < 295 then
                if n < 291 then
                  if n < 289 then
                    if n < 288 then
                      if n = 287 then ph J.toIndex false 2 1 else False
                    else
                      if n = 288 then ph J.toIndex false 2 2 else False
                  else
                    if n < 290 then
                      if n = 289 then ph J.toIndex false 2 3 else False
                    else
                      if n = 290 then ph J.toIndex false 2 4 else False
                else
                  if n < 293 then
                    if n < 292 then
                      if n = 291 then omitAt J.toIndex false 2 0 0 else False
                    else
                      if n = 292 then omitAt J.toIndex false 2 0 1 else False
                  else
                    if n < 294 then
                      if n = 293 then omitAt J.toIndex false 2 0 2 else False
                    else
                      if n = 294 then omitAt J.toIndex false 2 0 3 else False
              else
                if n < 299 then
                  if n < 297 then
                    if n < 296 then
                      if n = 295 then omitAt J.toIndex false 2 0 4 else False
                    else
                      if n = 296 then omitAt J.toIndex false 2 0 6 else False
                  else
                    if n < 298 then
                      if n = 297 then omitAt J.toIndex false 2 1 0 else False
                    else
                      if n = 298 then omitAt J.toIndex false 2 1 1 else False
                else
                  if n < 301 then
                    if n < 300 then
                      if n = 299 then omitAt J.toIndex false 2 1 2 else False
                    else
                      if n = 300 then omitAt J.toIndex false 2 1 3 else False
                  else
                    if n < 302 then
                      if n = 301 then omitAt J.toIndex false 2 1 4 else False
                    else
                      if n < 303 then
                        if n = 302 then omitAt J.toIndex false 2 1 6 else False
                      else
                        if n = 303 then omitAt J.toIndex false 2 3 0 else False
            else
              if n < 313 then
                if n < 308 then
                  if n < 306 then
                    if n < 305 then
                      if n = 304 then omitAt J.toIndex false 2 3 1 else False
                    else
                      if n = 305 then omitAt J.toIndex false 2 3 2 else False
                  else
                    if n < 307 then
                      if n = 306 then omitAt J.toIndex false 2 3 3 else False
                    else
                      if n = 307 then omitAt J.toIndex false 2 3 4 else False
                else
                  if n < 310 then
                    if n < 309 then
                      if n = 308 then omitAt J.toIndex false 2 3 6 else False
                    else
                      if n = 309 then omitAt J.toIndex false 2 4 0 else False
                  else
                    if n < 311 then
                      if n = 310 then omitAt J.toIndex false 2 4 1 else False
                    else
                      if n < 312 then
                        if n = 311 then omitAt J.toIndex false 2 4 2 else False
                      else
                        if n = 312 then omitAt J.toIndex false 2 4 3 else False
              else
                if n < 317 then
                  if n < 315 then
                    if n < 314 then
                      if n = 313 then omitAt J.toIndex false 2 4 4 else False
                    else
                      if n = 314 then omitAt J.toIndex false 2 4 6 else False
                  else
                    if n < 316 then
                      if n = 315 then omitAt J.toIndex false 2 5 0 else False
                    else
                      if n = 316 then omitAt J.toIndex false 2 5 1 else False
                else
                  if n < 319 then
                    if n < 318 then
                      if n = 317 then omitAt J.toIndex false 2 5 2 else False
                    else
                      if n = 318 then omitAt J.toIndex false 2 5 3 else False
                  else
                    if n < 320 then
                      if n = 319 then omitAt J.toIndex false 2 5 4 else False
                    else
                      if n < 321 then
                        if n = 320 then omitAt J.toIndex false 2 5 6 else False
                      else
                        if n = 321 then omitAt J.toIndex false 2 6 0 else False
          else
            if n < 340 then
              if n < 331 then
                if n < 326 then
                  if n < 324 then
                    if n < 323 then
                      if n = 322 then omitAt J.toIndex false 2 6 1 else False
                    else
                      if n = 323 then omitAt J.toIndex false 2 6 2 else False
                  else
                    if n < 325 then
                      if n = 324 then omitAt J.toIndex false 2 6 3 else False
                    else
                      if n = 325 then omitAt J.toIndex false 2 6 4 else False
                else
                  if n < 328 then
                    if n < 327 then
                      if n = 326 then omitAt J.toIndex false 2 6 6 else False
                    else
                      if n = 327 then omitAt J.toIndex false 2 7 0 else False
                  else
                    if n < 329 then
                      if n = 328 then omitAt J.toIndex false 2 7 1 else False
                    else
                      if n < 330 then
                        if n = 329 then omitAt J.toIndex false 2 7 2 else False
                      else
                        if n = 330 then omitAt J.toIndex false 2 7 3 else False
              else
                if n < 335 then
                  if n < 333 then
                    if n < 332 then
                      if n = 331 then omitAt J.toIndex false 2 7 4 else False
                    else
                      if n = 332 then omitAt J.toIndex false 2 7 6 else False
                  else
                    if n < 334 then
                      if n = 333 then J.r false 3 = 0 else False
                    else
                      if n = 334 then J.r false 3 = 1 else False
                else
                  if n < 337 then
                    if n < 336 then
                      if n = 335 then J.r false 3 = 2 else False
                    else
                      if n = 336 then J.r false 3 = 3 else False
                  else
                    if n < 338 then
                      if n = 337 then J.r false 3 = 4 else False
                    else
                      if n < 339 then
                        if n = 338 then J.r false 3 = 6 else False
                      else
                        if n = 339 then ph J.toIndex false 3 0 else False
            else
              if n < 349 then
                if n < 344 then
                  if n < 342 then
                    if n < 341 then
                      if n = 340 then ph J.toIndex false 3 1 else False
                    else
                      if n = 341 then ph J.toIndex false 3 2 else False
                  else
                    if n < 343 then
                      if n = 342 then ph J.toIndex false 3 3 else False
                    else
                      if n = 343 then ph J.toIndex false 3 4 else False
                else
                  if n < 346 then
                    if n < 345 then
                      if n = 344 then omitAt J.toIndex false 3 0 0 else False
                    else
                      if n = 345 then omitAt J.toIndex false 3 0 1 else False
                  else
                    if n < 347 then
                      if n = 346 then omitAt J.toIndex false 3 0 2 else False
                    else
                      if n < 348 then
                        if n = 347 then omitAt J.toIndex false 3 0 3 else False
                      else
                        if n = 348 then omitAt J.toIndex false 3 0 4 else False
              else
                if n < 353 then
                  if n < 351 then
                    if n < 350 then
                      if n = 349 then omitAt J.toIndex false 3 0 6 else False
                    else
                      if n = 350 then omitAt J.toIndex false 3 1 0 else False
                  else
                    if n < 352 then
                      if n = 351 then omitAt J.toIndex false 3 1 1 else False
                    else
                      if n = 352 then omitAt J.toIndex false 3 1 2 else False
                else
                  if n < 355 then
                    if n < 354 then
                      if n = 353 then omitAt J.toIndex false 3 1 3 else False
                    else
                      if n = 354 then omitAt J.toIndex false 3 1 4 else False
                  else
                    if n < 356 then
                      if n = 355 then omitAt J.toIndex false 3 1 6 else False
                    else
                      if n < 357 then
                        if n = 356 then omitAt J.toIndex false 3 2 0 else False
                      else
                        if n = 357 then omitAt J.toIndex false 3 2 1 else False
        else
          if n < 394 then
            if n < 376 then
              if n < 367 then
                if n < 362 then
                  if n < 360 then
                    if n < 359 then
                      if n = 358 then omitAt J.toIndex false 3 2 2 else False
                    else
                      if n = 359 then omitAt J.toIndex false 3 2 3 else False
                  else
                    if n < 361 then
                      if n = 360 then omitAt J.toIndex false 3 2 4 else False
                    else
                      if n = 361 then omitAt J.toIndex false 3 2 6 else False
                else
                  if n < 364 then
                    if n < 363 then
                      if n = 362 then omitAt J.toIndex false 3 4 0 else False
                    else
                      if n = 363 then omitAt J.toIndex false 3 4 1 else False
                  else
                    if n < 365 then
                      if n = 364 then omitAt J.toIndex false 3 4 2 else False
                    else
                      if n < 366 then
                        if n = 365 then omitAt J.toIndex false 3 4 3 else False
                      else
                        if n = 366 then omitAt J.toIndex false 3 4 4 else False
              else
                if n < 371 then
                  if n < 369 then
                    if n < 368 then
                      if n = 367 then omitAt J.toIndex false 3 4 6 else False
                    else
                      if n = 368 then omitAt J.toIndex false 3 5 0 else False
                  else
                    if n < 370 then
                      if n = 369 then omitAt J.toIndex false 3 5 1 else False
                    else
                      if n = 370 then omitAt J.toIndex false 3 5 2 else False
                else
                  if n < 373 then
                    if n < 372 then
                      if n = 371 then omitAt J.toIndex false 3 5 3 else False
                    else
                      if n = 372 then omitAt J.toIndex false 3 5 4 else False
                  else
                    if n < 374 then
                      if n = 373 then omitAt J.toIndex false 3 5 6 else False
                    else
                      if n < 375 then
                        if n = 374 then omitAt J.toIndex false 3 6 0 else False
                      else
                        if n = 375 then omitAt J.toIndex false 3 6 1 else False
            else
              if n < 385 then
                if n < 380 then
                  if n < 378 then
                    if n < 377 then
                      if n = 376 then omitAt J.toIndex false 3 6 2 else False
                    else
                      if n = 377 then omitAt J.toIndex false 3 6 3 else False
                  else
                    if n < 379 then
                      if n = 378 then omitAt J.toIndex false 3 6 4 else False
                    else
                      if n = 379 then omitAt J.toIndex false 3 6 6 else False
                else
                  if n < 382 then
                    if n < 381 then
                      if n = 380 then omitAt J.toIndex false 3 7 0 else False
                    else
                      if n = 381 then omitAt J.toIndex false 3 7 1 else False
                  else
                    if n < 383 then
                      if n = 382 then omitAt J.toIndex false 3 7 2 else False
                    else
                      if n < 384 then
                        if n = 383 then omitAt J.toIndex false 3 7 3 else False
                      else
                        if n = 384 then omitAt J.toIndex false 3 7 4 else False
              else
                if n < 389 then
                  if n < 387 then
                    if n < 386 then
                      if n = 385 then omitAt J.toIndex false 3 7 6 else False
                    else
                      if n = 386 then J.r false 4 = 0 else False
                  else
                    if n < 388 then
                      if n = 387 then J.r false 4 = 1 else False
                    else
                      if n = 388 then J.r false 4 = 2 else False
                else
                  if n < 391 then
                    if n < 390 then
                      if n = 389 then J.r false 4 = 3 else False
                    else
                      if n = 390 then J.r false 4 = 4 else False
                  else
                    if n < 392 then
                      if n = 391 then J.r false 4 = 6 else False
                    else
                      if n < 393 then
                        if n = 392 then ph J.toIndex false 4 0 else False
                      else
                        if n = 393 then ph J.toIndex false 4 1 else False
          else
            if n < 412 then
              if n < 403 then
                if n < 398 then
                  if n < 396 then
                    if n < 395 then
                      if n = 394 then ph J.toIndex false 4 2 else False
                    else
                      if n = 395 then ph J.toIndex false 4 3 else False
                  else
                    if n < 397 then
                      if n = 396 then ph J.toIndex false 4 4 else False
                    else
                      if n = 397 then omitAt J.toIndex false 4 0 0 else False
                else
                  if n < 400 then
                    if n < 399 then
                      if n = 398 then omitAt J.toIndex false 4 0 1 else False
                    else
                      if n = 399 then omitAt J.toIndex false 4 0 2 else False
                  else
                    if n < 401 then
                      if n = 400 then omitAt J.toIndex false 4 0 3 else False
                    else
                      if n < 402 then
                        if n = 401 then omitAt J.toIndex false 4 0 4 else False
                      else
                        if n = 402 then omitAt J.toIndex false 4 0 6 else False
              else
                if n < 407 then
                  if n < 405 then
                    if n < 404 then
                      if n = 403 then omitAt J.toIndex false 4 1 0 else False
                    else
                      if n = 404 then omitAt J.toIndex false 4 1 1 else False
                  else
                    if n < 406 then
                      if n = 405 then omitAt J.toIndex false 4 1 2 else False
                    else
                      if n = 406 then omitAt J.toIndex false 4 1 3 else False
                else
                  if n < 409 then
                    if n < 408 then
                      if n = 407 then omitAt J.toIndex false 4 1 4 else False
                    else
                      if n = 408 then omitAt J.toIndex false 4 1 6 else False
                  else
                    if n < 410 then
                      if n = 409 then omitAt J.toIndex false 4 2 0 else False
                    else
                      if n < 411 then
                        if n = 410 then omitAt J.toIndex false 4 2 1 else False
                      else
                        if n = 411 then omitAt J.toIndex false 4 2 2 else False
            else
              if n < 421 then
                if n < 416 then
                  if n < 414 then
                    if n < 413 then
                      if n = 412 then omitAt J.toIndex false 4 2 3 else False
                    else
                      if n = 413 then omitAt J.toIndex false 4 2 4 else False
                  else
                    if n < 415 then
                      if n = 414 then omitAt J.toIndex false 4 2 6 else False
                    else
                      if n = 415 then omitAt J.toIndex false 4 3 0 else False
                else
                  if n < 418 then
                    if n < 417 then
                      if n = 416 then omitAt J.toIndex false 4 3 1 else False
                    else
                      if n = 417 then omitAt J.toIndex false 4 3 2 else False
                  else
                    if n < 419 then
                      if n = 418 then omitAt J.toIndex false 4 3 3 else False
                    else
                      if n < 420 then
                        if n = 419 then omitAt J.toIndex false 4 3 4 else False
                      else
                        if n = 420 then omitAt J.toIndex false 4 3 6 else False
              else
                if n < 425 then
                  if n < 423 then
                    if n < 422 then
                      if n = 421 then omitAt J.toIndex false 4 5 0 else False
                    else
                      if n = 422 then omitAt J.toIndex false 4 5 1 else False
                  else
                    if n < 424 then
                      if n = 423 then omitAt J.toIndex false 4 5 2 else False
                    else
                      if n = 424 then omitAt J.toIndex false 4 5 3 else False
                else
                  if n < 427 then
                    if n < 426 then
                      if n = 425 then omitAt J.toIndex false 4 5 4 else False
                    else
                      if n = 426 then omitAt J.toIndex false 4 5 6 else False
                  else
                    if n < 428 then
                      if n = 427 then omitAt J.toIndex false 4 6 0 else False
                    else
                      if n < 429 then
                        if n = 428 then omitAt J.toIndex false 4 6 1 else False
                      else
                        if n = 429 then omitAt J.toIndex false 4 6 2 else False
      else
        if n < 501 then
          if n < 465 then
            if n < 447 then
              if n < 438 then
                if n < 434 then
                  if n < 432 then
                    if n < 431 then
                      if n = 430 then omitAt J.toIndex false 4 6 3 else False
                    else
                      if n = 431 then omitAt J.toIndex false 4 6 4 else False
                  else
                    if n < 433 then
                      if n = 432 then omitAt J.toIndex false 4 6 6 else False
                    else
                      if n = 433 then omitAt J.toIndex false 4 7 0 else False
                else
                  if n < 436 then
                    if n < 435 then
                      if n = 434 then omitAt J.toIndex false 4 7 1 else False
                    else
                      if n = 435 then omitAt J.toIndex false 4 7 2 else False
                  else
                    if n < 437 then
                      if n = 436 then omitAt J.toIndex false 4 7 3 else False
                    else
                      if n = 437 then omitAt J.toIndex false 4 7 4 else False
              else
                if n < 442 then
                  if n < 440 then
                    if n < 439 then
                      if n = 438 then omitAt J.toIndex false 4 7 6 else False
                    else
                      if n = 439 then J.r false 5 = 0 else False
                  else
                    if n < 441 then
                      if n = 440 then J.r false 5 = 1 else False
                    else
                      if n = 441 then J.r false 5 = 2 else False
                else
                  if n < 444 then
                    if n < 443 then
                      if n = 442 then J.r false 5 = 3 else False
                    else
                      if n = 443 then J.r false 5 = 4 else False
                  else
                    if n < 445 then
                      if n = 444 then J.r false 5 = 6 else False
                    else
                      if n < 446 then
                        if n = 445 then ph J.toIndex false 5 0 else False
                      else
                        if n = 446 then ph J.toIndex false 5 1 else False
            else
              if n < 456 then
                if n < 451 then
                  if n < 449 then
                    if n < 448 then
                      if n = 447 then ph J.toIndex false 5 2 else False
                    else
                      if n = 448 then ph J.toIndex false 5 3 else False
                  else
                    if n < 450 then
                      if n = 449 then ph J.toIndex false 5 4 else False
                    else
                      if n = 450 then omitAt J.toIndex false 5 0 0 else False
                else
                  if n < 453 then
                    if n < 452 then
                      if n = 451 then omitAt J.toIndex false 5 0 1 else False
                    else
                      if n = 452 then omitAt J.toIndex false 5 0 2 else False
                  else
                    if n < 454 then
                      if n = 453 then omitAt J.toIndex false 5 0 3 else False
                    else
                      if n < 455 then
                        if n = 454 then omitAt J.toIndex false 5 0 4 else False
                      else
                        if n = 455 then omitAt J.toIndex false 5 0 6 else False
              else
                if n < 460 then
                  if n < 458 then
                    if n < 457 then
                      if n = 456 then omitAt J.toIndex false 5 1 0 else False
                    else
                      if n = 457 then omitAt J.toIndex false 5 1 1 else False
                  else
                    if n < 459 then
                      if n = 458 then omitAt J.toIndex false 5 1 2 else False
                    else
                      if n = 459 then omitAt J.toIndex false 5 1 3 else False
                else
                  if n < 462 then
                    if n < 461 then
                      if n = 460 then omitAt J.toIndex false 5 1 4 else False
                    else
                      if n = 461 then omitAt J.toIndex false 5 1 6 else False
                  else
                    if n < 463 then
                      if n = 462 then omitAt J.toIndex false 5 2 0 else False
                    else
                      if n < 464 then
                        if n = 463 then omitAt J.toIndex false 5 2 1 else False
                      else
                        if n = 464 then omitAt J.toIndex false 5 2 2 else False
          else
            if n < 483 then
              if n < 474 then
                if n < 469 then
                  if n < 467 then
                    if n < 466 then
                      if n = 465 then omitAt J.toIndex false 5 2 3 else False
                    else
                      if n = 466 then omitAt J.toIndex false 5 2 4 else False
                  else
                    if n < 468 then
                      if n = 467 then omitAt J.toIndex false 5 2 6 else False
                    else
                      if n = 468 then omitAt J.toIndex false 5 3 0 else False
                else
                  if n < 471 then
                    if n < 470 then
                      if n = 469 then omitAt J.toIndex false 5 3 1 else False
                    else
                      if n = 470 then omitAt J.toIndex false 5 3 2 else False
                  else
                    if n < 472 then
                      if n = 471 then omitAt J.toIndex false 5 3 3 else False
                    else
                      if n < 473 then
                        if n = 472 then omitAt J.toIndex false 5 3 4 else False
                      else
                        if n = 473 then omitAt J.toIndex false 5 3 6 else False
              else
                if n < 478 then
                  if n < 476 then
                    if n < 475 then
                      if n = 474 then omitAt J.toIndex false 5 4 0 else False
                    else
                      if n = 475 then omitAt J.toIndex false 5 4 1 else False
                  else
                    if n < 477 then
                      if n = 476 then omitAt J.toIndex false 5 4 2 else False
                    else
                      if n = 477 then omitAt J.toIndex false 5 4 3 else False
                else
                  if n < 480 then
                    if n < 479 then
                      if n = 478 then omitAt J.toIndex false 5 4 4 else False
                    else
                      if n = 479 then omitAt J.toIndex false 5 4 6 else False
                  else
                    if n < 481 then
                      if n = 480 then omitAt J.toIndex false 5 6 0 else False
                    else
                      if n < 482 then
                        if n = 481 then omitAt J.toIndex false 5 6 1 else False
                      else
                        if n = 482 then omitAt J.toIndex false 5 6 2 else False
            else
              if n < 492 then
                if n < 487 then
                  if n < 485 then
                    if n < 484 then
                      if n = 483 then omitAt J.toIndex false 5 6 3 else False
                    else
                      if n = 484 then omitAt J.toIndex false 5 6 4 else False
                  else
                    if n < 486 then
                      if n = 485 then omitAt J.toIndex false 5 6 6 else False
                    else
                      if n = 486 then omitAt J.toIndex false 5 7 0 else False
                else
                  if n < 489 then
                    if n < 488 then
                      if n = 487 then omitAt J.toIndex false 5 7 1 else False
                    else
                      if n = 488 then omitAt J.toIndex false 5 7 2 else False
                  else
                    if n < 490 then
                      if n = 489 then omitAt J.toIndex false 5 7 3 else False
                    else
                      if n < 491 then
                        if n = 490 then omitAt J.toIndex false 5 7 4 else False
                      else
                        if n = 491 then omitAt J.toIndex false 5 7 6 else False
              else
                if n < 496 then
                  if n < 494 then
                    if n < 493 then
                      if n = 492 then J.r false 6 = 0 else False
                    else
                      if n = 493 then J.r false 6 = 1 else False
                  else
                    if n < 495 then
                      if n = 494 then J.r false 6 = 2 else False
                    else
                      if n = 495 then J.r false 6 = 3 else False
                else
                  if n < 498 then
                    if n < 497 then
                      if n = 496 then J.r false 6 = 4 else False
                    else
                      if n = 497 then J.r false 6 = 6 else False
                  else
                    if n < 499 then
                      if n = 498 then ph J.toIndex false 6 0 else False
                    else
                      if n < 500 then
                        if n = 499 then ph J.toIndex false 6 1 else False
                      else
                        if n = 500 then ph J.toIndex false 6 2 else False
        else
          if n < 537 then
            if n < 519 then
              if n < 510 then
                if n < 505 then
                  if n < 503 then
                    if n < 502 then
                      if n = 501 then ph J.toIndex false 6 3 else False
                    else
                      if n = 502 then ph J.toIndex false 6 4 else False
                  else
                    if n < 504 then
                      if n = 503 then omitAt J.toIndex false 6 0 0 else False
                    else
                      if n = 504 then omitAt J.toIndex false 6 0 1 else False
                else
                  if n < 507 then
                    if n < 506 then
                      if n = 505 then omitAt J.toIndex false 6 0 2 else False
                    else
                      if n = 506 then omitAt J.toIndex false 6 0 3 else False
                  else
                    if n < 508 then
                      if n = 507 then omitAt J.toIndex false 6 0 4 else False
                    else
                      if n < 509 then
                        if n = 508 then omitAt J.toIndex false 6 0 6 else False
                      else
                        if n = 509 then omitAt J.toIndex false 6 1 0 else False
              else
                if n < 514 then
                  if n < 512 then
                    if n < 511 then
                      if n = 510 then omitAt J.toIndex false 6 1 1 else False
                    else
                      if n = 511 then omitAt J.toIndex false 6 1 2 else False
                  else
                    if n < 513 then
                      if n = 512 then omitAt J.toIndex false 6 1 3 else False
                    else
                      if n = 513 then omitAt J.toIndex false 6 1 4 else False
                else
                  if n < 516 then
                    if n < 515 then
                      if n = 514 then omitAt J.toIndex false 6 1 6 else False
                    else
                      if n = 515 then omitAt J.toIndex false 6 2 0 else False
                  else
                    if n < 517 then
                      if n = 516 then omitAt J.toIndex false 6 2 1 else False
                    else
                      if n < 518 then
                        if n = 517 then omitAt J.toIndex false 6 2 2 else False
                      else
                        if n = 518 then omitAt J.toIndex false 6 2 3 else False
            else
              if n < 528 then
                if n < 523 then
                  if n < 521 then
                    if n < 520 then
                      if n = 519 then omitAt J.toIndex false 6 2 4 else False
                    else
                      if n = 520 then omitAt J.toIndex false 6 2 6 else False
                  else
                    if n < 522 then
                      if n = 521 then omitAt J.toIndex false 6 3 0 else False
                    else
                      if n = 522 then omitAt J.toIndex false 6 3 1 else False
                else
                  if n < 525 then
                    if n < 524 then
                      if n = 523 then omitAt J.toIndex false 6 3 2 else False
                    else
                      if n = 524 then omitAt J.toIndex false 6 3 3 else False
                  else
                    if n < 526 then
                      if n = 525 then omitAt J.toIndex false 6 3 4 else False
                    else
                      if n < 527 then
                        if n = 526 then omitAt J.toIndex false 6 3 6 else False
                      else
                        if n = 527 then omitAt J.toIndex false 6 4 0 else False
              else
                if n < 532 then
                  if n < 530 then
                    if n < 529 then
                      if n = 528 then omitAt J.toIndex false 6 4 1 else False
                    else
                      if n = 529 then omitAt J.toIndex false 6 4 2 else False
                  else
                    if n < 531 then
                      if n = 530 then omitAt J.toIndex false 6 4 3 else False
                    else
                      if n = 531 then omitAt J.toIndex false 6 4 4 else False
                else
                  if n < 534 then
                    if n < 533 then
                      if n = 532 then omitAt J.toIndex false 6 4 6 else False
                    else
                      if n = 533 then omitAt J.toIndex false 6 5 0 else False
                  else
                    if n < 535 then
                      if n = 534 then omitAt J.toIndex false 6 5 1 else False
                    else
                      if n < 536 then
                        if n = 535 then omitAt J.toIndex false 6 5 2 else False
                      else
                        if n = 536 then omitAt J.toIndex false 6 5 3 else False
          else
            if n < 555 then
              if n < 546 then
                if n < 541 then
                  if n < 539 then
                    if n < 538 then
                      if n = 537 then omitAt J.toIndex false 6 5 4 else False
                    else
                      if n = 538 then omitAt J.toIndex false 6 5 6 else False
                  else
                    if n < 540 then
                      if n = 539 then omitAt J.toIndex false 6 7 0 else False
                    else
                      if n = 540 then omitAt J.toIndex false 6 7 1 else False
                else
                  if n < 543 then
                    if n < 542 then
                      if n = 541 then omitAt J.toIndex false 6 7 2 else False
                    else
                      if n = 542 then omitAt J.toIndex false 6 7 3 else False
                  else
                    if n < 544 then
                      if n = 543 then omitAt J.toIndex false 6 7 4 else False
                    else
                      if n < 545 then
                        if n = 544 then omitAt J.toIndex false 6 7 6 else False
                      else
                        if n = 545 then J.r false 7 = 0 else False
              else
                if n < 550 then
                  if n < 548 then
                    if n < 547 then
                      if n = 546 then J.r false 7 = 1 else False
                    else
                      if n = 547 then J.r false 7 = 2 else False
                  else
                    if n < 549 then
                      if n = 548 then J.r false 7 = 3 else False
                    else
                      if n = 549 then J.r false 7 = 4 else False
                else
                  if n < 552 then
                    if n < 551 then
                      if n = 550 then J.r false 7 = 6 else False
                    else
                      if n = 551 then ph J.toIndex false 7 0 else False
                  else
                    if n < 553 then
                      if n = 552 then ph J.toIndex false 7 1 else False
                    else
                      if n < 554 then
                        if n = 553 then ph J.toIndex false 7 2 else False
                      else
                        if n = 554 then ph J.toIndex false 7 3 else False
            else
              if n < 564 then
                if n < 559 then
                  if n < 557 then
                    if n < 556 then
                      if n = 555 then ph J.toIndex false 7 4 else False
                    else
                      if n = 556 then targeted J.toIndex false 7 0 0 else False
                  else
                    if n < 558 then
                      if n = 557 then targeted J.toIndex false 7 0 1 else False
                    else
                      if n = 558 then targeted J.toIndex false 7 0 2 else False
                else
                  if n < 561 then
                    if n < 560 then
                      if n = 559 then targeted J.toIndex false 7 0 3 else False
                    else
                      if n = 560 then targeted J.toIndex false 7 0 4 else False
                  else
                    if n < 562 then
                      if n = 561 then targeted J.toIndex false 7 0 6 else False
                    else
                      if n < 563 then
                        if n = 562 then g J.toIndex true 0 5 else False
                      else
                        if n = 563 then targeted J.toIndex false 7 1 0 else False
              else
                if n < 568 then
                  if n < 566 then
                    if n < 565 then
                      if n = 564 then targeted J.toIndex false 7 1 1 else False
                    else
                      if n = 565 then targeted J.toIndex false 7 1 2 else False
                  else
                    if n < 567 then
                      if n = 566 then targeted J.toIndex false 7 1 3 else False
                    else
                      if n = 567 then targeted J.toIndex false 7 1 4 else False
                else
                  if n < 570 then
                    if n < 569 then
                      if n = 568 then targeted J.toIndex false 7 1 6 else False
                    else
                      if n = 569 then g J.toIndex true 1 5 else False
                  else
                    if n < 571 then
                      if n = 570 then targeted J.toIndex false 7 2 0 else False
                    else
                      if n < 572 then
                        if n = 571 then targeted J.toIndex false 7 2 1 else False
                      else
                        if n = 572 then targeted J.toIndex false 7 2 2 else False
  else
    if n < 859 then
      if n < 716 then
        if n < 644 then
          if n < 608 then
            if n < 590 then
              if n < 581 then
                if n < 577 then
                  if n < 575 then
                    if n < 574 then
                      if n = 573 then targeted J.toIndex false 7 2 3 else False
                    else
                      if n = 574 then targeted J.toIndex false 7 2 4 else False
                  else
                    if n < 576 then
                      if n = 575 then targeted J.toIndex false 7 2 6 else False
                    else
                      if n = 576 then g J.toIndex true 2 5 else False
                else
                  if n < 579 then
                    if n < 578 then
                      if n = 577 then targeted J.toIndex false 7 3 0 else False
                    else
                      if n = 578 then targeted J.toIndex false 7 3 1 else False
                  else
                    if n < 580 then
                      if n = 579 then targeted J.toIndex false 7 3 2 else False
                    else
                      if n = 580 then targeted J.toIndex false 7 3 3 else False
              else
                if n < 585 then
                  if n < 583 then
                    if n < 582 then
                      if n = 581 then targeted J.toIndex false 7 3 4 else False
                    else
                      if n = 582 then targeted J.toIndex false 7 3 6 else False
                  else
                    if n < 584 then
                      if n = 583 then g J.toIndex true 3 5 else False
                    else
                      if n = 584 then targeted J.toIndex false 7 4 0 else False
                else
                  if n < 587 then
                    if n < 586 then
                      if n = 585 then targeted J.toIndex false 7 4 1 else False
                    else
                      if n = 586 then targeted J.toIndex false 7 4 2 else False
                  else
                    if n < 588 then
                      if n = 587 then targeted J.toIndex false 7 4 3 else False
                    else
                      if n < 589 then
                        if n = 588 then targeted J.toIndex false 7 4 4 else False
                      else
                        if n = 589 then targeted J.toIndex false 7 4 6 else False
            else
              if n < 599 then
                if n < 594 then
                  if n < 592 then
                    if n < 591 then
                      if n = 590 then g J.toIndex true 4 5 else False
                    else
                      if n = 591 then targeted J.toIndex false 7 5 0 else False
                  else
                    if n < 593 then
                      if n = 592 then targeted J.toIndex false 7 5 1 else False
                    else
                      if n = 593 then targeted J.toIndex false 7 5 2 else False
                else
                  if n < 596 then
                    if n < 595 then
                      if n = 594 then targeted J.toIndex false 7 5 3 else False
                    else
                      if n = 595 then targeted J.toIndex false 7 5 4 else False
                  else
                    if n < 597 then
                      if n = 596 then targeted J.toIndex false 7 5 6 else False
                    else
                      if n < 598 then
                        if n = 597 then g J.toIndex true 5 5 else False
                      else
                        if n = 598 then targeted J.toIndex false 7 6 0 else False
              else
                if n < 603 then
                  if n < 601 then
                    if n < 600 then
                      if n = 599 then targeted J.toIndex false 7 6 1 else False
                    else
                      if n = 600 then targeted J.toIndex false 7 6 2 else False
                  else
                    if n < 602 then
                      if n = 601 then targeted J.toIndex false 7 6 3 else False
                    else
                      if n = 602 then targeted J.toIndex false 7 6 4 else False
                else
                  if n < 605 then
                    if n < 604 then
                      if n = 603 then targeted J.toIndex false 7 6 6 else False
                    else
                      if n = 604 then g J.toIndex true 6 5 else False
                  else
                    if n < 606 then
                      if n = 605 then targeted J.toIndex false 7 7 0 else False
                    else
                      if n < 607 then
                        if n = 606 then targeted J.toIndex false 7 7 1 else False
                      else
                        if n = 607 then targeted J.toIndex false 7 7 2 else False
          else
            if n < 626 then
              if n < 617 then
                if n < 612 then
                  if n < 610 then
                    if n < 609 then
                      if n = 608 then targeted J.toIndex false 7 7 3 else False
                    else
                      if n = 609 then targeted J.toIndex false 7 7 4 else False
                  else
                    if n < 611 then
                      if n = 610 then targeted J.toIndex false 7 7 6 else False
                    else
                      if n = 611 then g J.toIndex true 7 5 else False
                else
                  if n < 614 then
                    if n < 613 then
                      if n = 612 then own J.toIndex false 7 0 else False
                    else
                      if n = 613 then omitAt J.toIndex false 7 0 0 else False
                  else
                    if n < 615 then
                      if n = 614 then omitAt J.toIndex false 7 0 1 else False
                    else
                      if n < 616 then
                        if n = 615 then omitAt J.toIndex false 7 0 2 else False
                      else
                        if n = 616 then omitAt J.toIndex false 7 0 3 else False
              else
                if n < 621 then
                  if n < 619 then
                    if n < 618 then
                      if n = 617 then omitAt J.toIndex false 7 0 4 else False
                    else
                      if n = 618 then omitAt J.toIndex false 7 0 6 else False
                  else
                    if n < 620 then
                      if n = 619 then own J.toIndex false 7 1 else False
                    else
                      if n = 620 then omitAt J.toIndex false 7 1 0 else False
                else
                  if n < 623 then
                    if n < 622 then
                      if n = 621 then omitAt J.toIndex false 7 1 1 else False
                    else
                      if n = 622 then omitAt J.toIndex false 7 1 2 else False
                  else
                    if n < 624 then
                      if n = 623 then omitAt J.toIndex false 7 1 3 else False
                    else
                      if n < 625 then
                        if n = 624 then omitAt J.toIndex false 7 1 4 else False
                      else
                        if n = 625 then omitAt J.toIndex false 7 1 6 else False
            else
              if n < 635 then
                if n < 630 then
                  if n < 628 then
                    if n < 627 then
                      if n = 626 then own J.toIndex false 7 2 else False
                    else
                      if n = 627 then omitAt J.toIndex false 7 2 0 else False
                  else
                    if n < 629 then
                      if n = 628 then omitAt J.toIndex false 7 2 1 else False
                    else
                      if n = 629 then omitAt J.toIndex false 7 2 2 else False
                else
                  if n < 632 then
                    if n < 631 then
                      if n = 630 then omitAt J.toIndex false 7 2 3 else False
                    else
                      if n = 631 then omitAt J.toIndex false 7 2 4 else False
                  else
                    if n < 633 then
                      if n = 632 then omitAt J.toIndex false 7 2 6 else False
                    else
                      if n < 634 then
                        if n = 633 then own J.toIndex false 7 3 else False
                      else
                        if n = 634 then omitAt J.toIndex false 7 3 0 else False
              else
                if n < 639 then
                  if n < 637 then
                    if n < 636 then
                      if n = 635 then omitAt J.toIndex false 7 3 1 else False
                    else
                      if n = 636 then omitAt J.toIndex false 7 3 2 else False
                  else
                    if n < 638 then
                      if n = 637 then omitAt J.toIndex false 7 3 3 else False
                    else
                      if n = 638 then omitAt J.toIndex false 7 3 4 else False
                else
                  if n < 641 then
                    if n < 640 then
                      if n = 639 then omitAt J.toIndex false 7 3 6 else False
                    else
                      if n = 640 then own J.toIndex false 7 4 else False
                  else
                    if n < 642 then
                      if n = 641 then omitAt J.toIndex false 7 4 0 else False
                    else
                      if n < 643 then
                        if n = 642 then omitAt J.toIndex false 7 4 1 else False
                      else
                        if n = 643 then omitAt J.toIndex false 7 4 2 else False
        else
          if n < 680 then
            if n < 662 then
              if n < 653 then
                if n < 648 then
                  if n < 646 then
                    if n < 645 then
                      if n = 644 then omitAt J.toIndex false 7 4 3 else False
                    else
                      if n = 645 then omitAt J.toIndex false 7 4 4 else False
                  else
                    if n < 647 then
                      if n = 646 then omitAt J.toIndex false 7 4 6 else False
                    else
                      if n = 647 then own J.toIndex false 7 5 else False
                else
                  if n < 650 then
                    if n < 649 then
                      if n = 648 then omitAt J.toIndex false 7 5 0 else False
                    else
                      if n = 649 then omitAt J.toIndex false 7 5 1 else False
                  else
                    if n < 651 then
                      if n = 650 then omitAt J.toIndex false 7 5 2 else False
                    else
                      if n < 652 then
                        if n = 651 then omitAt J.toIndex false 7 5 3 else False
                      else
                        if n = 652 then omitAt J.toIndex false 7 5 4 else False
              else
                if n < 657 then
                  if n < 655 then
                    if n < 654 then
                      if n = 653 then omitAt J.toIndex false 7 5 6 else False
                    else
                      if n = 654 then own J.toIndex false 7 6 else False
                  else
                    if n < 656 then
                      if n = 655 then omitAt J.toIndex false 7 6 0 else False
                    else
                      if n = 656 then omitAt J.toIndex false 7 6 1 else False
                else
                  if n < 659 then
                    if n < 658 then
                      if n = 657 then omitAt J.toIndex false 7 6 2 else False
                    else
                      if n = 658 then omitAt J.toIndex false 7 6 3 else False
                  else
                    if n < 660 then
                      if n = 659 then omitAt J.toIndex false 7 6 4 else False
                    else
                      if n < 661 then
                        if n = 660 then omitAt J.toIndex false 7 6 6 else False
                      else
                        if n = 661 then J.r true 0 = 0 else False
            else
              if n < 671 then
                if n < 666 then
                  if n < 664 then
                    if n < 663 then
                      if n = 662 then J.r true 0 = 1 else False
                    else
                      if n = 663 then J.r true 0 = 2 else False
                  else
                    if n < 665 then
                      if n = 664 then J.r true 0 = 3 else False
                    else
                      if n = 665 then J.r true 0 = 4 else False
                else
                  if n < 668 then
                    if n < 667 then
                      if n = 666 then J.r true 0 = 5 else False
                    else
                      if n = 667 then ph J.toIndex true 0 0 else False
                  else
                    if n < 669 then
                      if n = 668 then ph J.toIndex true 0 1 else False
                    else
                      if n < 670 then
                        if n = 669 then ph J.toIndex true 0 2 else False
                      else
                        if n = 670 then ph J.toIndex true 0 3 else False
              else
                if n < 675 then
                  if n < 673 then
                    if n < 672 then
                      if n = 671 then ph J.toIndex true 0 4 else False
                    else
                      if n = 672 then pure J.toIndex true 0 else False
                  else
                    if n < 674 then
                      if n = 673 then pure J.toIndex true 1 else False
                    else
                      if n = 674 then pure J.toIndex true 2 else False
                else
                  if n < 677 then
                    if n < 676 then
                      if n = 675 then pure J.toIndex true 3 else False
                    else
                      if n = 676 then pure J.toIndex true 4 else False
                  else
                    if n < 678 then
                      if n = 677 then omitAt J.toIndex true 0 1 0 else False
                    else
                      if n < 679 then
                        if n = 678 then omitAt J.toIndex true 0 1 1 else False
                      else
                        if n = 679 then omitAt J.toIndex true 0 1 2 else False
          else
            if n < 698 then
              if n < 689 then
                if n < 684 then
                  if n < 682 then
                    if n < 681 then
                      if n = 680 then omitAt J.toIndex true 0 1 3 else False
                    else
                      if n = 681 then omitAt J.toIndex true 0 1 4 else False
                  else
                    if n < 683 then
                      if n = 682 then omitAt J.toIndex true 0 1 5 else False
                    else
                      if n = 683 then omitAt J.toIndex true 0 2 0 else False
                else
                  if n < 686 then
                    if n < 685 then
                      if n = 684 then omitAt J.toIndex true 0 2 1 else False
                    else
                      if n = 685 then omitAt J.toIndex true 0 2 2 else False
                  else
                    if n < 687 then
                      if n = 686 then omitAt J.toIndex true 0 2 3 else False
                    else
                      if n < 688 then
                        if n = 687 then omitAt J.toIndex true 0 2 4 else False
                      else
                        if n = 688 then omitAt J.toIndex true 0 2 5 else False
              else
                if n < 693 then
                  if n < 691 then
                    if n < 690 then
                      if n = 689 then omitAt J.toIndex true 0 3 0 else False
                    else
                      if n = 690 then omitAt J.toIndex true 0 3 1 else False
                  else
                    if n < 692 then
                      if n = 691 then omitAt J.toIndex true 0 3 2 else False
                    else
                      if n = 692 then omitAt J.toIndex true 0 3 3 else False
                else
                  if n < 695 then
                    if n < 694 then
                      if n = 693 then omitAt J.toIndex true 0 3 4 else False
                    else
                      if n = 694 then omitAt J.toIndex true 0 3 5 else False
                  else
                    if n < 696 then
                      if n = 695 then omitAt J.toIndex true 0 4 0 else False
                    else
                      if n < 697 then
                        if n = 696 then omitAt J.toIndex true 0 4 1 else False
                      else
                        if n = 697 then omitAt J.toIndex true 0 4 2 else False
            else
              if n < 707 then
                if n < 702 then
                  if n < 700 then
                    if n < 699 then
                      if n = 698 then omitAt J.toIndex true 0 4 3 else False
                    else
                      if n = 699 then omitAt J.toIndex true 0 4 4 else False
                  else
                    if n < 701 then
                      if n = 700 then omitAt J.toIndex true 0 4 5 else False
                    else
                      if n = 701 then omitAt J.toIndex true 0 5 0 else False
                else
                  if n < 704 then
                    if n < 703 then
                      if n = 702 then omitAt J.toIndex true 0 5 1 else False
                    else
                      if n = 703 then omitAt J.toIndex true 0 5 2 else False
                  else
                    if n < 705 then
                      if n = 704 then omitAt J.toIndex true 0 5 3 else False
                    else
                      if n < 706 then
                        if n = 705 then omitAt J.toIndex true 0 5 4 else False
                      else
                        if n = 706 then omitAt J.toIndex true 0 5 5 else False
              else
                if n < 711 then
                  if n < 709 then
                    if n < 708 then
                      if n = 707 then omitAt J.toIndex true 0 6 0 else False
                    else
                      if n = 708 then omitAt J.toIndex true 0 6 1 else False
                  else
                    if n < 710 then
                      if n = 709 then omitAt J.toIndex true 0 6 2 else False
                    else
                      if n = 710 then omitAt J.toIndex true 0 6 3 else False
                else
                  if n < 713 then
                    if n < 712 then
                      if n = 711 then omitAt J.toIndex true 0 6 4 else False
                    else
                      if n = 712 then omitAt J.toIndex true 0 6 5 else False
                  else
                    if n < 714 then
                      if n = 713 then omitAt J.toIndex true 0 7 0 else False
                    else
                      if n < 715 then
                        if n = 714 then omitAt J.toIndex true 0 7 1 else False
                      else
                        if n = 715 then omitAt J.toIndex true 0 7 2 else False
      else
        if n < 787 then
          if n < 751 then
            if n < 733 then
              if n < 724 then
                if n < 720 then
                  if n < 718 then
                    if n < 717 then
                      if n = 716 then omitAt J.toIndex true 0 7 3 else False
                    else
                      if n = 717 then omitAt J.toIndex true 0 7 4 else False
                  else
                    if n < 719 then
                      if n = 718 then omitAt J.toIndex true 0 7 5 else False
                    else
                      if n = 719 then J.r true 1 = 0 else False
                else
                  if n < 722 then
                    if n < 721 then
                      if n = 720 then J.r true 1 = 1 else False
                    else
                      if n = 721 then J.r true 1 = 2 else False
                  else
                    if n < 723 then
                      if n = 722 then J.r true 1 = 3 else False
                    else
                      if n = 723 then J.r true 1 = 4 else False
              else
                if n < 728 then
                  if n < 726 then
                    if n < 725 then
                      if n = 724 then J.r true 1 = 5 else False
                    else
                      if n = 725 then ph J.toIndex true 1 0 else False
                  else
                    if n < 727 then
                      if n = 726 then ph J.toIndex true 1 1 else False
                    else
                      if n = 727 then ph J.toIndex true 1 2 else False
                else
                  if n < 730 then
                    if n < 729 then
                      if n = 728 then ph J.toIndex true 1 3 else False
                    else
                      if n = 729 then ph J.toIndex true 1 4 else False
                  else
                    if n < 731 then
                      if n = 730 then omitAt J.toIndex true 1 0 0 else False
                    else
                      if n < 732 then
                        if n = 731 then omitAt J.toIndex true 1 0 1 else False
                      else
                        if n = 732 then omitAt J.toIndex true 1 0 2 else False
            else
              if n < 742 then
                if n < 737 then
                  if n < 735 then
                    if n < 734 then
                      if n = 733 then omitAt J.toIndex true 1 0 3 else False
                    else
                      if n = 734 then omitAt J.toIndex true 1 0 4 else False
                  else
                    if n < 736 then
                      if n = 735 then omitAt J.toIndex true 1 0 5 else False
                    else
                      if n = 736 then omitAt J.toIndex true 1 2 0 else False
                else
                  if n < 739 then
                    if n < 738 then
                      if n = 737 then omitAt J.toIndex true 1 2 1 else False
                    else
                      if n = 738 then omitAt J.toIndex true 1 2 2 else False
                  else
                    if n < 740 then
                      if n = 739 then omitAt J.toIndex true 1 2 3 else False
                    else
                      if n < 741 then
                        if n = 740 then omitAt J.toIndex true 1 2 4 else False
                      else
                        if n = 741 then omitAt J.toIndex true 1 2 5 else False
              else
                if n < 746 then
                  if n < 744 then
                    if n < 743 then
                      if n = 742 then omitAt J.toIndex true 1 3 0 else False
                    else
                      if n = 743 then omitAt J.toIndex true 1 3 1 else False
                  else
                    if n < 745 then
                      if n = 744 then omitAt J.toIndex true 1 3 2 else False
                    else
                      if n = 745 then omitAt J.toIndex true 1 3 3 else False
                else
                  if n < 748 then
                    if n < 747 then
                      if n = 746 then omitAt J.toIndex true 1 3 4 else False
                    else
                      if n = 747 then omitAt J.toIndex true 1 3 5 else False
                  else
                    if n < 749 then
                      if n = 748 then omitAt J.toIndex true 1 4 0 else False
                    else
                      if n < 750 then
                        if n = 749 then omitAt J.toIndex true 1 4 1 else False
                      else
                        if n = 750 then omitAt J.toIndex true 1 4 2 else False
          else
            if n < 769 then
              if n < 760 then
                if n < 755 then
                  if n < 753 then
                    if n < 752 then
                      if n = 751 then omitAt J.toIndex true 1 4 3 else False
                    else
                      if n = 752 then omitAt J.toIndex true 1 4 4 else False
                  else
                    if n < 754 then
                      if n = 753 then omitAt J.toIndex true 1 4 5 else False
                    else
                      if n = 754 then omitAt J.toIndex true 1 5 0 else False
                else
                  if n < 757 then
                    if n < 756 then
                      if n = 755 then omitAt J.toIndex true 1 5 1 else False
                    else
                      if n = 756 then omitAt J.toIndex true 1 5 2 else False
                  else
                    if n < 758 then
                      if n = 757 then omitAt J.toIndex true 1 5 3 else False
                    else
                      if n < 759 then
                        if n = 758 then omitAt J.toIndex true 1 5 4 else False
                      else
                        if n = 759 then omitAt J.toIndex true 1 5 5 else False
              else
                if n < 764 then
                  if n < 762 then
                    if n < 761 then
                      if n = 760 then omitAt J.toIndex true 1 6 0 else False
                    else
                      if n = 761 then omitAt J.toIndex true 1 6 1 else False
                  else
                    if n < 763 then
                      if n = 762 then omitAt J.toIndex true 1 6 2 else False
                    else
                      if n = 763 then omitAt J.toIndex true 1 6 3 else False
                else
                  if n < 766 then
                    if n < 765 then
                      if n = 764 then omitAt J.toIndex true 1 6 4 else False
                    else
                      if n = 765 then omitAt J.toIndex true 1 6 5 else False
                  else
                    if n < 767 then
                      if n = 766 then omitAt J.toIndex true 1 7 0 else False
                    else
                      if n < 768 then
                        if n = 767 then omitAt J.toIndex true 1 7 1 else False
                      else
                        if n = 768 then omitAt J.toIndex true 1 7 2 else False
            else
              if n < 778 then
                if n < 773 then
                  if n < 771 then
                    if n < 770 then
                      if n = 769 then omitAt J.toIndex true 1 7 3 else False
                    else
                      if n = 770 then omitAt J.toIndex true 1 7 4 else False
                  else
                    if n < 772 then
                      if n = 771 then omitAt J.toIndex true 1 7 5 else False
                    else
                      if n = 772 then J.r true 2 = 0 else False
                else
                  if n < 775 then
                    if n < 774 then
                      if n = 773 then J.r true 2 = 1 else False
                    else
                      if n = 774 then J.r true 2 = 2 else False
                  else
                    if n < 776 then
                      if n = 775 then J.r true 2 = 3 else False
                    else
                      if n < 777 then
                        if n = 776 then J.r true 2 = 4 else False
                      else
                        if n = 777 then J.r true 2 = 5 else False
              else
                if n < 782 then
                  if n < 780 then
                    if n < 779 then
                      if n = 778 then ph J.toIndex true 2 0 else False
                    else
                      if n = 779 then ph J.toIndex true 2 1 else False
                  else
                    if n < 781 then
                      if n = 780 then ph J.toIndex true 2 2 else False
                    else
                      if n = 781 then ph J.toIndex true 2 3 else False
                else
                  if n < 784 then
                    if n < 783 then
                      if n = 782 then ph J.toIndex true 2 4 else False
                    else
                      if n = 783 then omitAt J.toIndex true 2 0 0 else False
                  else
                    if n < 785 then
                      if n = 784 then omitAt J.toIndex true 2 0 1 else False
                    else
                      if n < 786 then
                        if n = 785 then omitAt J.toIndex true 2 0 2 else False
                      else
                        if n = 786 then omitAt J.toIndex true 2 0 3 else False
        else
          if n < 823 then
            if n < 805 then
              if n < 796 then
                if n < 791 then
                  if n < 789 then
                    if n < 788 then
                      if n = 787 then omitAt J.toIndex true 2 0 4 else False
                    else
                      if n = 788 then omitAt J.toIndex true 2 0 5 else False
                  else
                    if n < 790 then
                      if n = 789 then omitAt J.toIndex true 2 1 0 else False
                    else
                      if n = 790 then omitAt J.toIndex true 2 1 1 else False
                else
                  if n < 793 then
                    if n < 792 then
                      if n = 791 then omitAt J.toIndex true 2 1 2 else False
                    else
                      if n = 792 then omitAt J.toIndex true 2 1 3 else False
                  else
                    if n < 794 then
                      if n = 793 then omitAt J.toIndex true 2 1 4 else False
                    else
                      if n < 795 then
                        if n = 794 then omitAt J.toIndex true 2 1 5 else False
                      else
                        if n = 795 then omitAt J.toIndex true 2 3 0 else False
              else
                if n < 800 then
                  if n < 798 then
                    if n < 797 then
                      if n = 796 then omitAt J.toIndex true 2 3 1 else False
                    else
                      if n = 797 then omitAt J.toIndex true 2 3 2 else False
                  else
                    if n < 799 then
                      if n = 798 then omitAt J.toIndex true 2 3 3 else False
                    else
                      if n = 799 then omitAt J.toIndex true 2 3 4 else False
                else
                  if n < 802 then
                    if n < 801 then
                      if n = 800 then omitAt J.toIndex true 2 3 5 else False
                    else
                      if n = 801 then omitAt J.toIndex true 2 4 0 else False
                  else
                    if n < 803 then
                      if n = 802 then omitAt J.toIndex true 2 4 1 else False
                    else
                      if n < 804 then
                        if n = 803 then omitAt J.toIndex true 2 4 2 else False
                      else
                        if n = 804 then omitAt J.toIndex true 2 4 3 else False
            else
              if n < 814 then
                if n < 809 then
                  if n < 807 then
                    if n < 806 then
                      if n = 805 then omitAt J.toIndex true 2 4 4 else False
                    else
                      if n = 806 then omitAt J.toIndex true 2 4 5 else False
                  else
                    if n < 808 then
                      if n = 807 then omitAt J.toIndex true 2 5 0 else False
                    else
                      if n = 808 then omitAt J.toIndex true 2 5 1 else False
                else
                  if n < 811 then
                    if n < 810 then
                      if n = 809 then omitAt J.toIndex true 2 5 2 else False
                    else
                      if n = 810 then omitAt J.toIndex true 2 5 3 else False
                  else
                    if n < 812 then
                      if n = 811 then omitAt J.toIndex true 2 5 4 else False
                    else
                      if n < 813 then
                        if n = 812 then omitAt J.toIndex true 2 5 5 else False
                      else
                        if n = 813 then omitAt J.toIndex true 2 6 0 else False
              else
                if n < 818 then
                  if n < 816 then
                    if n < 815 then
                      if n = 814 then omitAt J.toIndex true 2 6 1 else False
                    else
                      if n = 815 then omitAt J.toIndex true 2 6 2 else False
                  else
                    if n < 817 then
                      if n = 816 then omitAt J.toIndex true 2 6 3 else False
                    else
                      if n = 817 then omitAt J.toIndex true 2 6 4 else False
                else
                  if n < 820 then
                    if n < 819 then
                      if n = 818 then omitAt J.toIndex true 2 6 5 else False
                    else
                      if n = 819 then omitAt J.toIndex true 2 7 0 else False
                  else
                    if n < 821 then
                      if n = 820 then omitAt J.toIndex true 2 7 1 else False
                    else
                      if n < 822 then
                        if n = 821 then omitAt J.toIndex true 2 7 2 else False
                      else
                        if n = 822 then omitAt J.toIndex true 2 7 3 else False
          else
            if n < 841 then
              if n < 832 then
                if n < 827 then
                  if n < 825 then
                    if n < 824 then
                      if n = 823 then omitAt J.toIndex true 2 7 4 else False
                    else
                      if n = 824 then omitAt J.toIndex true 2 7 5 else False
                  else
                    if n < 826 then
                      if n = 825 then J.r true 3 = 0 else False
                    else
                      if n = 826 then J.r true 3 = 1 else False
                else
                  if n < 829 then
                    if n < 828 then
                      if n = 827 then J.r true 3 = 2 else False
                    else
                      if n = 828 then J.r true 3 = 3 else False
                  else
                    if n < 830 then
                      if n = 829 then J.r true 3 = 4 else False
                    else
                      if n < 831 then
                        if n = 830 then J.r true 3 = 5 else False
                      else
                        if n = 831 then ph J.toIndex true 3 0 else False
              else
                if n < 836 then
                  if n < 834 then
                    if n < 833 then
                      if n = 832 then ph J.toIndex true 3 1 else False
                    else
                      if n = 833 then ph J.toIndex true 3 2 else False
                  else
                    if n < 835 then
                      if n = 834 then ph J.toIndex true 3 3 else False
                    else
                      if n = 835 then ph J.toIndex true 3 4 else False
                else
                  if n < 838 then
                    if n < 837 then
                      if n = 836 then omitAt J.toIndex true 3 0 0 else False
                    else
                      if n = 837 then omitAt J.toIndex true 3 0 1 else False
                  else
                    if n < 839 then
                      if n = 838 then omitAt J.toIndex true 3 0 2 else False
                    else
                      if n < 840 then
                        if n = 839 then omitAt J.toIndex true 3 0 3 else False
                      else
                        if n = 840 then omitAt J.toIndex true 3 0 4 else False
            else
              if n < 850 then
                if n < 845 then
                  if n < 843 then
                    if n < 842 then
                      if n = 841 then omitAt J.toIndex true 3 0 5 else False
                    else
                      if n = 842 then omitAt J.toIndex true 3 1 0 else False
                  else
                    if n < 844 then
                      if n = 843 then omitAt J.toIndex true 3 1 1 else False
                    else
                      if n = 844 then omitAt J.toIndex true 3 1 2 else False
                else
                  if n < 847 then
                    if n < 846 then
                      if n = 845 then omitAt J.toIndex true 3 1 3 else False
                    else
                      if n = 846 then omitAt J.toIndex true 3 1 4 else False
                  else
                    if n < 848 then
                      if n = 847 then omitAt J.toIndex true 3 1 5 else False
                    else
                      if n < 849 then
                        if n = 848 then omitAt J.toIndex true 3 2 0 else False
                      else
                        if n = 849 then omitAt J.toIndex true 3 2 1 else False
              else
                if n < 854 then
                  if n < 852 then
                    if n < 851 then
                      if n = 850 then omitAt J.toIndex true 3 2 2 else False
                    else
                      if n = 851 then omitAt J.toIndex true 3 2 3 else False
                  else
                    if n < 853 then
                      if n = 852 then omitAt J.toIndex true 3 2 4 else False
                    else
                      if n = 853 then omitAt J.toIndex true 3 2 5 else False
                else
                  if n < 856 then
                    if n < 855 then
                      if n = 854 then omitAt J.toIndex true 3 4 0 else False
                    else
                      if n = 855 then omitAt J.toIndex true 3 4 1 else False
                  else
                    if n < 857 then
                      if n = 856 then omitAt J.toIndex true 3 4 2 else False
                    else
                      if n < 858 then
                        if n = 857 then omitAt J.toIndex true 3 4 3 else False
                      else
                        if n = 858 then omitAt J.toIndex true 3 4 4 else False
    else
      if n < 1002 then
        if n < 930 then
          if n < 894 then
            if n < 876 then
              if n < 867 then
                if n < 863 then
                  if n < 861 then
                    if n < 860 then
                      if n = 859 then omitAt J.toIndex true 3 4 5 else False
                    else
                      if n = 860 then omitAt J.toIndex true 3 5 0 else False
                  else
                    if n < 862 then
                      if n = 861 then omitAt J.toIndex true 3 5 1 else False
                    else
                      if n = 862 then omitAt J.toIndex true 3 5 2 else False
                else
                  if n < 865 then
                    if n < 864 then
                      if n = 863 then omitAt J.toIndex true 3 5 3 else False
                    else
                      if n = 864 then omitAt J.toIndex true 3 5 4 else False
                  else
                    if n < 866 then
                      if n = 865 then omitAt J.toIndex true 3 5 5 else False
                    else
                      if n = 866 then omitAt J.toIndex true 3 6 0 else False
              else
                if n < 871 then
                  if n < 869 then
                    if n < 868 then
                      if n = 867 then omitAt J.toIndex true 3 6 1 else False
                    else
                      if n = 868 then omitAt J.toIndex true 3 6 2 else False
                  else
                    if n < 870 then
                      if n = 869 then omitAt J.toIndex true 3 6 3 else False
                    else
                      if n = 870 then omitAt J.toIndex true 3 6 4 else False
                else
                  if n < 873 then
                    if n < 872 then
                      if n = 871 then omitAt J.toIndex true 3 6 5 else False
                    else
                      if n = 872 then omitAt J.toIndex true 3 7 0 else False
                  else
                    if n < 874 then
                      if n = 873 then omitAt J.toIndex true 3 7 1 else False
                    else
                      if n < 875 then
                        if n = 874 then omitAt J.toIndex true 3 7 2 else False
                      else
                        if n = 875 then omitAt J.toIndex true 3 7 3 else False
            else
              if n < 885 then
                if n < 880 then
                  if n < 878 then
                    if n < 877 then
                      if n = 876 then omitAt J.toIndex true 3 7 4 else False
                    else
                      if n = 877 then omitAt J.toIndex true 3 7 5 else False
                  else
                    if n < 879 then
                      if n = 878 then J.r true 4 = 0 else False
                    else
                      if n = 879 then J.r true 4 = 1 else False
                else
                  if n < 882 then
                    if n < 881 then
                      if n = 880 then J.r true 4 = 2 else False
                    else
                      if n = 881 then J.r true 4 = 3 else False
                  else
                    if n < 883 then
                      if n = 882 then J.r true 4 = 4 else False
                    else
                      if n < 884 then
                        if n = 883 then J.r true 4 = 5 else False
                      else
                        if n = 884 then ph J.toIndex true 4 0 else False
              else
                if n < 889 then
                  if n < 887 then
                    if n < 886 then
                      if n = 885 then ph J.toIndex true 4 1 else False
                    else
                      if n = 886 then ph J.toIndex true 4 2 else False
                  else
                    if n < 888 then
                      if n = 887 then ph J.toIndex true 4 3 else False
                    else
                      if n = 888 then ph J.toIndex true 4 4 else False
                else
                  if n < 891 then
                    if n < 890 then
                      if n = 889 then omitAt J.toIndex true 4 0 0 else False
                    else
                      if n = 890 then omitAt J.toIndex true 4 0 1 else False
                  else
                    if n < 892 then
                      if n = 891 then omitAt J.toIndex true 4 0 2 else False
                    else
                      if n < 893 then
                        if n = 892 then omitAt J.toIndex true 4 0 3 else False
                      else
                        if n = 893 then omitAt J.toIndex true 4 0 4 else False
          else
            if n < 912 then
              if n < 903 then
                if n < 898 then
                  if n < 896 then
                    if n < 895 then
                      if n = 894 then omitAt J.toIndex true 4 0 5 else False
                    else
                      if n = 895 then omitAt J.toIndex true 4 1 0 else False
                  else
                    if n < 897 then
                      if n = 896 then omitAt J.toIndex true 4 1 1 else False
                    else
                      if n = 897 then omitAt J.toIndex true 4 1 2 else False
                else
                  if n < 900 then
                    if n < 899 then
                      if n = 898 then omitAt J.toIndex true 4 1 3 else False
                    else
                      if n = 899 then omitAt J.toIndex true 4 1 4 else False
                  else
                    if n < 901 then
                      if n = 900 then omitAt J.toIndex true 4 1 5 else False
                    else
                      if n < 902 then
                        if n = 901 then omitAt J.toIndex true 4 2 0 else False
                      else
                        if n = 902 then omitAt J.toIndex true 4 2 1 else False
              else
                if n < 907 then
                  if n < 905 then
                    if n < 904 then
                      if n = 903 then omitAt J.toIndex true 4 2 2 else False
                    else
                      if n = 904 then omitAt J.toIndex true 4 2 3 else False
                  else
                    if n < 906 then
                      if n = 905 then omitAt J.toIndex true 4 2 4 else False
                    else
                      if n = 906 then omitAt J.toIndex true 4 2 5 else False
                else
                  if n < 909 then
                    if n < 908 then
                      if n = 907 then omitAt J.toIndex true 4 3 0 else False
                    else
                      if n = 908 then omitAt J.toIndex true 4 3 1 else False
                  else
                    if n < 910 then
                      if n = 909 then omitAt J.toIndex true 4 3 2 else False
                    else
                      if n < 911 then
                        if n = 910 then omitAt J.toIndex true 4 3 3 else False
                      else
                        if n = 911 then omitAt J.toIndex true 4 3 4 else False
            else
              if n < 921 then
                if n < 916 then
                  if n < 914 then
                    if n < 913 then
                      if n = 912 then omitAt J.toIndex true 4 3 5 else False
                    else
                      if n = 913 then omitAt J.toIndex true 4 5 0 else False
                  else
                    if n < 915 then
                      if n = 914 then omitAt J.toIndex true 4 5 1 else False
                    else
                      if n = 915 then omitAt J.toIndex true 4 5 2 else False
                else
                  if n < 918 then
                    if n < 917 then
                      if n = 916 then omitAt J.toIndex true 4 5 3 else False
                    else
                      if n = 917 then omitAt J.toIndex true 4 5 4 else False
                  else
                    if n < 919 then
                      if n = 918 then omitAt J.toIndex true 4 5 5 else False
                    else
                      if n < 920 then
                        if n = 919 then omitAt J.toIndex true 4 6 0 else False
                      else
                        if n = 920 then omitAt J.toIndex true 4 6 1 else False
              else
                if n < 925 then
                  if n < 923 then
                    if n < 922 then
                      if n = 921 then omitAt J.toIndex true 4 6 2 else False
                    else
                      if n = 922 then omitAt J.toIndex true 4 6 3 else False
                  else
                    if n < 924 then
                      if n = 923 then omitAt J.toIndex true 4 6 4 else False
                    else
                      if n = 924 then omitAt J.toIndex true 4 6 5 else False
                else
                  if n < 927 then
                    if n < 926 then
                      if n = 925 then omitAt J.toIndex true 4 7 0 else False
                    else
                      if n = 926 then omitAt J.toIndex true 4 7 1 else False
                  else
                    if n < 928 then
                      if n = 927 then omitAt J.toIndex true 4 7 2 else False
                    else
                      if n < 929 then
                        if n = 928 then omitAt J.toIndex true 4 7 3 else False
                      else
                        if n = 929 then omitAt J.toIndex true 4 7 4 else False
        else
          if n < 966 then
            if n < 948 then
              if n < 939 then
                if n < 934 then
                  if n < 932 then
                    if n < 931 then
                      if n = 930 then omitAt J.toIndex true 4 7 5 else False
                    else
                      if n = 931 then J.r true 5 = 0 else False
                  else
                    if n < 933 then
                      if n = 932 then J.r true 5 = 1 else False
                    else
                      if n = 933 then J.r true 5 = 2 else False
                else
                  if n < 936 then
                    if n < 935 then
                      if n = 934 then J.r true 5 = 3 else False
                    else
                      if n = 935 then J.r true 5 = 4 else False
                  else
                    if n < 937 then
                      if n = 936 then J.r true 5 = 5 else False
                    else
                      if n < 938 then
                        if n = 937 then ph J.toIndex true 5 0 else False
                      else
                        if n = 938 then ph J.toIndex true 5 1 else False
              else
                if n < 943 then
                  if n < 941 then
                    if n < 940 then
                      if n = 939 then ph J.toIndex true 5 2 else False
                    else
                      if n = 940 then ph J.toIndex true 5 3 else False
                  else
                    if n < 942 then
                      if n = 941 then ph J.toIndex true 5 4 else False
                    else
                      if n = 942 then omitAt J.toIndex true 5 0 0 else False
                else
                  if n < 945 then
                    if n < 944 then
                      if n = 943 then omitAt J.toIndex true 5 0 1 else False
                    else
                      if n = 944 then omitAt J.toIndex true 5 0 2 else False
                  else
                    if n < 946 then
                      if n = 945 then omitAt J.toIndex true 5 0 3 else False
                    else
                      if n < 947 then
                        if n = 946 then omitAt J.toIndex true 5 0 4 else False
                      else
                        if n = 947 then omitAt J.toIndex true 5 0 5 else False
            else
              if n < 957 then
                if n < 952 then
                  if n < 950 then
                    if n < 949 then
                      if n = 948 then omitAt J.toIndex true 5 1 0 else False
                    else
                      if n = 949 then omitAt J.toIndex true 5 1 1 else False
                  else
                    if n < 951 then
                      if n = 950 then omitAt J.toIndex true 5 1 2 else False
                    else
                      if n = 951 then omitAt J.toIndex true 5 1 3 else False
                else
                  if n < 954 then
                    if n < 953 then
                      if n = 952 then omitAt J.toIndex true 5 1 4 else False
                    else
                      if n = 953 then omitAt J.toIndex true 5 1 5 else False
                  else
                    if n < 955 then
                      if n = 954 then omitAt J.toIndex true 5 2 0 else False
                    else
                      if n < 956 then
                        if n = 955 then omitAt J.toIndex true 5 2 1 else False
                      else
                        if n = 956 then omitAt J.toIndex true 5 2 2 else False
              else
                if n < 961 then
                  if n < 959 then
                    if n < 958 then
                      if n = 957 then omitAt J.toIndex true 5 2 3 else False
                    else
                      if n = 958 then omitAt J.toIndex true 5 2 4 else False
                  else
                    if n < 960 then
                      if n = 959 then omitAt J.toIndex true 5 2 5 else False
                    else
                      if n = 960 then omitAt J.toIndex true 5 3 0 else False
                else
                  if n < 963 then
                    if n < 962 then
                      if n = 961 then omitAt J.toIndex true 5 3 1 else False
                    else
                      if n = 962 then omitAt J.toIndex true 5 3 2 else False
                  else
                    if n < 964 then
                      if n = 963 then omitAt J.toIndex true 5 3 3 else False
                    else
                      if n < 965 then
                        if n = 964 then omitAt J.toIndex true 5 3 4 else False
                      else
                        if n = 965 then omitAt J.toIndex true 5 3 5 else False
          else
            if n < 984 then
              if n < 975 then
                if n < 970 then
                  if n < 968 then
                    if n < 967 then
                      if n = 966 then omitAt J.toIndex true 5 4 0 else False
                    else
                      if n = 967 then omitAt J.toIndex true 5 4 1 else False
                  else
                    if n < 969 then
                      if n = 968 then omitAt J.toIndex true 5 4 2 else False
                    else
                      if n = 969 then omitAt J.toIndex true 5 4 3 else False
                else
                  if n < 972 then
                    if n < 971 then
                      if n = 970 then omitAt J.toIndex true 5 4 4 else False
                    else
                      if n = 971 then omitAt J.toIndex true 5 4 5 else False
                  else
                    if n < 973 then
                      if n = 972 then omitAt J.toIndex true 5 6 0 else False
                    else
                      if n < 974 then
                        if n = 973 then omitAt J.toIndex true 5 6 1 else False
                      else
                        if n = 974 then omitAt J.toIndex true 5 6 2 else False
              else
                if n < 979 then
                  if n < 977 then
                    if n < 976 then
                      if n = 975 then omitAt J.toIndex true 5 6 3 else False
                    else
                      if n = 976 then omitAt J.toIndex true 5 6 4 else False
                  else
                    if n < 978 then
                      if n = 977 then omitAt J.toIndex true 5 6 5 else False
                    else
                      if n = 978 then omitAt J.toIndex true 5 7 0 else False
                else
                  if n < 981 then
                    if n < 980 then
                      if n = 979 then omitAt J.toIndex true 5 7 1 else False
                    else
                      if n = 980 then omitAt J.toIndex true 5 7 2 else False
                  else
                    if n < 982 then
                      if n = 981 then omitAt J.toIndex true 5 7 3 else False
                    else
                      if n < 983 then
                        if n = 982 then omitAt J.toIndex true 5 7 4 else False
                      else
                        if n = 983 then omitAt J.toIndex true 5 7 5 else False
            else
              if n < 993 then
                if n < 988 then
                  if n < 986 then
                    if n < 985 then
                      if n = 984 then J.r true 6 = 0 else False
                    else
                      if n = 985 then J.r true 6 = 1 else False
                  else
                    if n < 987 then
                      if n = 986 then J.r true 6 = 2 else False
                    else
                      if n = 987 then J.r true 6 = 3 else False
                else
                  if n < 990 then
                    if n < 989 then
                      if n = 988 then J.r true 6 = 4 else False
                    else
                      if n = 989 then J.r true 6 = 5 else False
                  else
                    if n < 991 then
                      if n = 990 then ph J.toIndex true 6 0 else False
                    else
                      if n < 992 then
                        if n = 991 then ph J.toIndex true 6 1 else False
                      else
                        if n = 992 then ph J.toIndex true 6 2 else False
              else
                if n < 997 then
                  if n < 995 then
                    if n < 994 then
                      if n = 993 then ph J.toIndex true 6 3 else False
                    else
                      if n = 994 then ph J.toIndex true 6 4 else False
                  else
                    if n < 996 then
                      if n = 995 then omitAt J.toIndex true 6 0 0 else False
                    else
                      if n = 996 then omitAt J.toIndex true 6 0 1 else False
                else
                  if n < 999 then
                    if n < 998 then
                      if n = 997 then omitAt J.toIndex true 6 0 2 else False
                    else
                      if n = 998 then omitAt J.toIndex true 6 0 3 else False
                  else
                    if n < 1000 then
                      if n = 999 then omitAt J.toIndex true 6 0 4 else False
                    else
                      if n < 1001 then
                        if n = 1000 then omitAt J.toIndex true 6 0 5 else False
                      else
                        if n = 1001 then omitAt J.toIndex true 6 1 0 else False
      else
        if n < 1073 then
          if n < 1037 then
            if n < 1019 then
              if n < 1010 then
                if n < 1006 then
                  if n < 1004 then
                    if n < 1003 then
                      if n = 1002 then omitAt J.toIndex true 6 1 1 else False
                    else
                      if n = 1003 then omitAt J.toIndex true 6 1 2 else False
                  else
                    if n < 1005 then
                      if n = 1004 then omitAt J.toIndex true 6 1 3 else False
                    else
                      if n = 1005 then omitAt J.toIndex true 6 1 4 else False
                else
                  if n < 1008 then
                    if n < 1007 then
                      if n = 1006 then omitAt J.toIndex true 6 1 5 else False
                    else
                      if n = 1007 then omitAt J.toIndex true 6 2 0 else False
                  else
                    if n < 1009 then
                      if n = 1008 then omitAt J.toIndex true 6 2 1 else False
                    else
                      if n = 1009 then omitAt J.toIndex true 6 2 2 else False
              else
                if n < 1014 then
                  if n < 1012 then
                    if n < 1011 then
                      if n = 1010 then omitAt J.toIndex true 6 2 3 else False
                    else
                      if n = 1011 then omitAt J.toIndex true 6 2 4 else False
                  else
                    if n < 1013 then
                      if n = 1012 then omitAt J.toIndex true 6 2 5 else False
                    else
                      if n = 1013 then omitAt J.toIndex true 6 3 0 else False
                else
                  if n < 1016 then
                    if n < 1015 then
                      if n = 1014 then omitAt J.toIndex true 6 3 1 else False
                    else
                      if n = 1015 then omitAt J.toIndex true 6 3 2 else False
                  else
                    if n < 1017 then
                      if n = 1016 then omitAt J.toIndex true 6 3 3 else False
                    else
                      if n < 1018 then
                        if n = 1017 then omitAt J.toIndex true 6 3 4 else False
                      else
                        if n = 1018 then omitAt J.toIndex true 6 3 5 else False
            else
              if n < 1028 then
                if n < 1023 then
                  if n < 1021 then
                    if n < 1020 then
                      if n = 1019 then omitAt J.toIndex true 6 4 0 else False
                    else
                      if n = 1020 then omitAt J.toIndex true 6 4 1 else False
                  else
                    if n < 1022 then
                      if n = 1021 then omitAt J.toIndex true 6 4 2 else False
                    else
                      if n = 1022 then omitAt J.toIndex true 6 4 3 else False
                else
                  if n < 1025 then
                    if n < 1024 then
                      if n = 1023 then omitAt J.toIndex true 6 4 4 else False
                    else
                      if n = 1024 then omitAt J.toIndex true 6 4 5 else False
                  else
                    if n < 1026 then
                      if n = 1025 then omitAt J.toIndex true 6 5 0 else False
                    else
                      if n < 1027 then
                        if n = 1026 then omitAt J.toIndex true 6 5 1 else False
                      else
                        if n = 1027 then omitAt J.toIndex true 6 5 2 else False
              else
                if n < 1032 then
                  if n < 1030 then
                    if n < 1029 then
                      if n = 1028 then omitAt J.toIndex true 6 5 3 else False
                    else
                      if n = 1029 then omitAt J.toIndex true 6 5 4 else False
                  else
                    if n < 1031 then
                      if n = 1030 then omitAt J.toIndex true 6 5 5 else False
                    else
                      if n = 1031 then omitAt J.toIndex true 6 7 0 else False
                else
                  if n < 1034 then
                    if n < 1033 then
                      if n = 1032 then omitAt J.toIndex true 6 7 1 else False
                    else
                      if n = 1033 then omitAt J.toIndex true 6 7 2 else False
                  else
                    if n < 1035 then
                      if n = 1034 then omitAt J.toIndex true 6 7 3 else False
                    else
                      if n < 1036 then
                        if n = 1035 then omitAt J.toIndex true 6 7 4 else False
                      else
                        if n = 1036 then omitAt J.toIndex true 6 7 5 else False
          else
            if n < 1055 then
              if n < 1046 then
                if n < 1041 then
                  if n < 1039 then
                    if n < 1038 then
                      if n = 1037 then J.r true 7 = 0 else False
                    else
                      if n = 1038 then J.r true 7 = 1 else False
                  else
                    if n < 1040 then
                      if n = 1039 then J.r true 7 = 2 else False
                    else
                      if n = 1040 then J.r true 7 = 3 else False
                else
                  if n < 1043 then
                    if n < 1042 then
                      if n = 1041 then J.r true 7 = 4 else False
                    else
                      if n = 1042 then J.r true 7 = 5 else False
                  else
                    if n < 1044 then
                      if n = 1043 then ph J.toIndex true 7 0 else False
                    else
                      if n < 1045 then
                        if n = 1044 then ph J.toIndex true 7 1 else False
                      else
                        if n = 1045 then ph J.toIndex true 7 2 else False
              else
                if n < 1050 then
                  if n < 1048 then
                    if n < 1047 then
                      if n = 1046 then ph J.toIndex true 7 3 else False
                    else
                      if n = 1047 then ph J.toIndex true 7 4 else False
                  else
                    if n < 1049 then
                      if n = 1048 then targeted J.toIndex true 7 0 0 else False
                    else
                      if n = 1049 then targeted J.toIndex true 7 0 1 else False
                else
                  if n < 1052 then
                    if n < 1051 then
                      if n = 1050 then targeted J.toIndex true 7 0 2 else False
                    else
                      if n = 1051 then targeted J.toIndex true 7 0 3 else False
                  else
                    if n < 1053 then
                      if n = 1052 then targeted J.toIndex true 7 0 4 else False
                    else
                      if n < 1054 then
                        if n = 1053 then targeted J.toIndex true 7 0 5 else False
                      else
                        if n = 1054 then targeted J.toIndex true 7 1 0 else False
            else
              if n < 1064 then
                if n < 1059 then
                  if n < 1057 then
                    if n < 1056 then
                      if n = 1055 then targeted J.toIndex true 7 1 1 else False
                    else
                      if n = 1056 then targeted J.toIndex true 7 1 2 else False
                  else
                    if n < 1058 then
                      if n = 1057 then targeted J.toIndex true 7 1 3 else False
                    else
                      if n = 1058 then targeted J.toIndex true 7 1 4 else False
                else
                  if n < 1061 then
                    if n < 1060 then
                      if n = 1059 then targeted J.toIndex true 7 1 5 else False
                    else
                      if n = 1060 then targeted J.toIndex true 7 2 0 else False
                  else
                    if n < 1062 then
                      if n = 1061 then targeted J.toIndex true 7 2 1 else False
                    else
                      if n < 1063 then
                        if n = 1062 then targeted J.toIndex true 7 2 2 else False
                      else
                        if n = 1063 then targeted J.toIndex true 7 2 3 else False
              else
                if n < 1068 then
                  if n < 1066 then
                    if n < 1065 then
                      if n = 1064 then targeted J.toIndex true 7 2 4 else False
                    else
                      if n = 1065 then targeted J.toIndex true 7 2 5 else False
                  else
                    if n < 1067 then
                      if n = 1066 then targeted J.toIndex true 7 3 0 else False
                    else
                      if n = 1067 then targeted J.toIndex true 7 3 1 else False
                else
                  if n < 1070 then
                    if n < 1069 then
                      if n = 1068 then targeted J.toIndex true 7 3 2 else False
                    else
                      if n = 1069 then targeted J.toIndex true 7 3 3 else False
                  else
                    if n < 1071 then
                      if n = 1070 then targeted J.toIndex true 7 3 4 else False
                    else
                      if n < 1072 then
                        if n = 1071 then targeted J.toIndex true 7 3 5 else False
                      else
                        if n = 1072 then targeted J.toIndex true 7 4 0 else False
        else
          if n < 1109 then
            if n < 1091 then
              if n < 1082 then
                if n < 1077 then
                  if n < 1075 then
                    if n < 1074 then
                      if n = 1073 then targeted J.toIndex true 7 4 1 else False
                    else
                      if n = 1074 then targeted J.toIndex true 7 4 2 else False
                  else
                    if n < 1076 then
                      if n = 1075 then targeted J.toIndex true 7 4 3 else False
                    else
                      if n = 1076 then targeted J.toIndex true 7 4 4 else False
                else
                  if n < 1079 then
                    if n < 1078 then
                      if n = 1077 then targeted J.toIndex true 7 4 5 else False
                    else
                      if n = 1078 then targeted J.toIndex true 7 5 0 else False
                  else
                    if n < 1080 then
                      if n = 1079 then targeted J.toIndex true 7 5 1 else False
                    else
                      if n < 1081 then
                        if n = 1080 then targeted J.toIndex true 7 5 2 else False
                      else
                        if n = 1081 then targeted J.toIndex true 7 5 3 else False
              else
                if n < 1086 then
                  if n < 1084 then
                    if n < 1083 then
                      if n = 1082 then targeted J.toIndex true 7 5 4 else False
                    else
                      if n = 1083 then targeted J.toIndex true 7 5 5 else False
                  else
                    if n < 1085 then
                      if n = 1084 then targeted J.toIndex true 7 6 0 else False
                    else
                      if n = 1085 then targeted J.toIndex true 7 6 1 else False
                else
                  if n < 1088 then
                    if n < 1087 then
                      if n = 1086 then targeted J.toIndex true 7 6 2 else False
                    else
                      if n = 1087 then targeted J.toIndex true 7 6 3 else False
                  else
                    if n < 1089 then
                      if n = 1088 then targeted J.toIndex true 7 6 4 else False
                    else
                      if n < 1090 then
                        if n = 1089 then targeted J.toIndex true 7 6 5 else False
                      else
                        if n = 1090 then targeted J.toIndex true 7 7 0 else False
            else
              if n < 1100 then
                if n < 1095 then
                  if n < 1093 then
                    if n < 1092 then
                      if n = 1091 then targeted J.toIndex true 7 7 1 else False
                    else
                      if n = 1092 then targeted J.toIndex true 7 7 2 else False
                  else
                    if n < 1094 then
                      if n = 1093 then targeted J.toIndex true 7 7 3 else False
                    else
                      if n = 1094 then targeted J.toIndex true 7 7 4 else False
                else
                  if n < 1097 then
                    if n < 1096 then
                      if n = 1095 then targeted J.toIndex true 7 7 5 else False
                    else
                      if n = 1096 then own J.toIndex true 7 0 else False
                  else
                    if n < 1098 then
                      if n = 1097 then omitAt J.toIndex true 7 0 0 else False
                    else
                      if n < 1099 then
                        if n = 1098 then omitAt J.toIndex true 7 0 1 else False
                      else
                        if n = 1099 then omitAt J.toIndex true 7 0 2 else False
              else
                if n < 1104 then
                  if n < 1102 then
                    if n < 1101 then
                      if n = 1100 then omitAt J.toIndex true 7 0 3 else False
                    else
                      if n = 1101 then omitAt J.toIndex true 7 0 4 else False
                  else
                    if n < 1103 then
                      if n = 1102 then omitAt J.toIndex true 7 0 5 else False
                    else
                      if n = 1103 then own J.toIndex true 7 1 else False
                else
                  if n < 1106 then
                    if n < 1105 then
                      if n = 1104 then omitAt J.toIndex true 7 1 0 else False
                    else
                      if n = 1105 then omitAt J.toIndex true 7 1 1 else False
                  else
                    if n < 1107 then
                      if n = 1106 then omitAt J.toIndex true 7 1 2 else False
                    else
                      if n < 1108 then
                        if n = 1107 then omitAt J.toIndex true 7 1 3 else False
                      else
                        if n = 1108 then omitAt J.toIndex true 7 1 4 else False
          else
            if n < 1127 then
              if n < 1118 then
                if n < 1113 then
                  if n < 1111 then
                    if n < 1110 then
                      if n = 1109 then omitAt J.toIndex true 7 1 5 else False
                    else
                      if n = 1110 then own J.toIndex true 7 2 else False
                  else
                    if n < 1112 then
                      if n = 1111 then omitAt J.toIndex true 7 2 0 else False
                    else
                      if n = 1112 then omitAt J.toIndex true 7 2 1 else False
                else
                  if n < 1115 then
                    if n < 1114 then
                      if n = 1113 then omitAt J.toIndex true 7 2 2 else False
                    else
                      if n = 1114 then omitAt J.toIndex true 7 2 3 else False
                  else
                    if n < 1116 then
                      if n = 1115 then omitAt J.toIndex true 7 2 4 else False
                    else
                      if n < 1117 then
                        if n = 1116 then omitAt J.toIndex true 7 2 5 else False
                      else
                        if n = 1117 then own J.toIndex true 7 3 else False
              else
                if n < 1122 then
                  if n < 1120 then
                    if n < 1119 then
                      if n = 1118 then omitAt J.toIndex true 7 3 0 else False
                    else
                      if n = 1119 then omitAt J.toIndex true 7 3 1 else False
                  else
                    if n < 1121 then
                      if n = 1120 then omitAt J.toIndex true 7 3 2 else False
                    else
                      if n = 1121 then omitAt J.toIndex true 7 3 3 else False
                else
                  if n < 1124 then
                    if n < 1123 then
                      if n = 1122 then omitAt J.toIndex true 7 3 4 else False
                    else
                      if n = 1123 then omitAt J.toIndex true 7 3 5 else False
                  else
                    if n < 1125 then
                      if n = 1124 then own J.toIndex true 7 4 else False
                    else
                      if n < 1126 then
                        if n = 1125 then omitAt J.toIndex true 7 4 0 else False
                      else
                        if n = 1126 then omitAt J.toIndex true 7 4 1 else False
            else
              if n < 1136 then
                if n < 1131 then
                  if n < 1129 then
                    if n < 1128 then
                      if n = 1127 then omitAt J.toIndex true 7 4 2 else False
                    else
                      if n = 1128 then omitAt J.toIndex true 7 4 3 else False
                  else
                    if n < 1130 then
                      if n = 1129 then omitAt J.toIndex true 7 4 4 else False
                    else
                      if n = 1130 then omitAt J.toIndex true 7 4 5 else False
                else
                  if n < 1133 then
                    if n < 1132 then
                      if n = 1131 then own J.toIndex true 7 5 else False
                    else
                      if n = 1132 then omitAt J.toIndex true 7 5 0 else False
                  else
                    if n < 1134 then
                      if n = 1133 then omitAt J.toIndex true 7 5 1 else False
                    else
                      if n < 1135 then
                        if n = 1134 then omitAt J.toIndex true 7 5 2 else False
                      else
                        if n = 1135 then omitAt J.toIndex true 7 5 3 else False
              else
                if n < 1140 then
                  if n < 1138 then
                    if n < 1137 then
                      if n = 1136 then omitAt J.toIndex true 7 5 4 else False
                    else
                      if n = 1137 then omitAt J.toIndex true 7 5 5 else False
                  else
                    if n < 1139 then
                      if n = 1138 then own J.toIndex true 7 6 else False
                    else
                      if n = 1139 then omitAt J.toIndex true 7 6 0 else False
                else
                  if n < 1142 then
                    if n < 1141 then
                      if n = 1140 then omitAt J.toIndex true 7 6 1 else False
                    else
                      if n = 1141 then omitAt J.toIndex true 7 6 2 else False
                  else
                    if n < 1143 then
                      if n = 1142 then omitAt J.toIndex true 7 6 3 else False
                    else
                      if n < 1144 then
                        if n = 1143 then omitAt J.toIndex true 7 6 4 else False
                      else
                        if n = 1144 then omitAt J.toIndex true 7 6 5 else False
theorem cutP {P0 : Prop} (bad : ¬ P0 → False) : P0 := by
  classical
  exact if a0 : ¬ P0 then (False.elim (bad a0)) else (let z := a0; (Classical.byContradiction (fun n => z n)))

theorem cutPPPPP {P0 P1 P2 P3 P4 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (False.elim (bad a0 a1 a2 a3 a4)) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPPP {P0 P1 P2 P3 P4 P5 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPPPP {P0 P1 P2 P3 P4 P5 P6 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → ¬ P6 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ P6 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : ¬ P6 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6)) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutN {P0 : Prop} (bad : P0 → False) : ¬ P0 := by
  classical
  exact if a0 : P0 then (False.elim (bad a0)) else (let z := a0; z)

theorem cutNP {P0 P1 : Prop} (bad : P0 → ¬ P1 → False) : ¬ P0 ∨ P1 := by
  classical
  exact if a0 : P0 then (if a1 : ¬ P1 then (False.elim (bad a0 a1)) else (let z := a1; (Or.inr (Classical.byContradiction (fun n => z n))))) else (let z := a0; (Or.inl z))

theorem cutNPPPPPP {P0 P1 P2 P3 P4 P5 P6 : Prop} (bad : P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → ¬ P6 → False) : ¬ P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ P6 := by
  classical
  exact if a0 : P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : ¬ P6 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6)) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl z))

theorem cutNN {P0 P1 : Prop} (bad : P0 → P1 → False) : ¬ P0 ∨ ¬ P1 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (False.elim (bad a0 a1)) else (let z := a1; (Or.inr z))) else (let z := a0; (Or.inl z))

theorem cutNNP {P0 P1 P2 : Prop} (bad : P0 → P1 → ¬ P2 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (False.elim (bad a0 a1 a2)) else (let z := a2; (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNN {P0 P1 P2 P3 : Prop} (bad : P0 → P1 → P2 → P3 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (False.elim (bad a0 a1 a2 a3)) else (let z := a3; (Or.inr (Or.inr (Or.inr z))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))
theorem selected {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨7,1,1⟩ : Shape)) (d p r) (hp : p < (⟨7,1,1⟩ : Shape).n d) (h : J.r d p = r) : loc J.toIndex d p r := h ▸ J.localizes d p hp
theorem none0 {P : Nat → Prop} (some : ∃ r, (⟨7,1,1⟩ : Shape).allowed false r ∧ P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) (h4 : ¬P 4) (h5 : ¬P 6) : False := by
  obtain ⟨r,ok,yes⟩ := some
  change r < 5 ∨ (6 ≤ r ∧ r < 7) at ok
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
theorem none1 {P : Nat → Prop} (some : ∃ r, (⟨7,1,1⟩ : Shape).allowed true r ∧ P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) (h4 : ¬P 4) (h5 : ¬P 5) : False := by
  obtain ⟨r,ok,yes⟩ := some
  change r < 5 ∨ (5 ≤ r ∧ r < 6) at ok
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
theorem none2 {P : Nat → Prop} (some : ∃ r < 5, P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) (h4 : ¬P 4) : False := by
  obtain ⟨r,ok,yes⟩ := some
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> contradiction

end Cached8101.SQ711Trace
