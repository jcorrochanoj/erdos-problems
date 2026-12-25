import Erdos879Small.Data.C00
import Erdos879Small.Data.C01
import Erdos879Small.Data.C02
import Erdos879Small.Data.C03
import Erdos879Small.Data.C04
import Erdos879Small.Data.C05
import Erdos879Small.Data.C06
import Erdos879Small.Data.C07
import Erdos879Small.Data.C08
import Erdos879Small.Data.C09
import Erdos879Small.Data.C10
import Erdos879Small.Data.C11
import Erdos879Small.Data.C12
import Erdos879Small.Data.C13
import Erdos879Small.Data.C14
import Erdos879Small.Data.C15
import Erdos879Small.Data.C16
import Erdos879Small.Data.C17
import Erdos879Small.Data.C18
import Erdos879Small.Data.C19
import Erdos879Small.Data.C20
import Erdos879Small.Data.C21
import Erdos879Small.Data.C22
import Erdos879Small.Data.C23

namespace Erdos879Small

/-- **Strong structure for every `1 ≤ n ≤ 200000`**, checked by Lean's kernel. -/
theorem strong_small : ∀ n, 1 ≤ n → n ≤ 200000 → Strong n := by
  intro n h1 h2
  by_cases h : n ≤ 12543
  · exact C00.strong n (by omega) h
  by_cases h : n ≤ 24335
  · exact C01.strong n (by omega) h
  by_cases h : n ≤ 34968
  · exact C02.strong n (by omega) h
  by_cases h : n ≤ 44943
  · exact C03.strong n (by omega) h
  by_cases h : n ≤ 54755
  · exact C04.strong n (by omega) h
  by_cases h : n ≤ 64008
  · exact C05.strong n (by omega) h
  by_cases h : n ≤ 72899
  · exact C06.strong n (by omega) h
  by_cases h : n ≤ 81795
  · exact C07.strong n (by omega) h
  by_cases h : n ≤ 89999
  · exact C08.strong n (by omega) h
  by_cases h : n ≤ 97968
  · exact C09.strong n (by omega) h
  by_cases h : n ≤ 106275
  · exact C10.strong n (by omega) h
  by_cases h : n ≤ 114243
  · exact C11.strong n (by omega) h
  by_cases h : n ≤ 121800
  · exact C12.strong n (by omega) h
  by_cases h : n ≤ 129599
  · exact C13.strong n (by omega) h
  by_cases h : n ≤ 137640
  · exact C14.strong n (by omega) h
  by_cases h : n ≤ 144399
  · exact C15.strong n (by omega) h
  by_cases h : n ≤ 152099
  · exact C16.strong n (by omega) h
  by_cases h : n ≤ 159200
  · exact C17.strong n (by omega) h
  by_cases h : n ≤ 166463
  · exact C18.strong n (by omega) h
  by_cases h : n ≤ 173888
  · exact C19.strong n (by omega) h
  by_cases h : n ≤ 180624
  · exact C20.strong n (by omega) h
  by_cases h : n ≤ 187488
  · exact C21.strong n (by omega) h
  by_cases h : n ≤ 194480
  · exact C22.strong n (by omega) h
  by_cases h : n ≤ 200000
  · exact C23.strong n (by omega) h
  omega

end Erdos879Small
