import MatchingPTAS.ResourceSerialReachedCondition

/-! Conditional interface for dispatch by a bank of horizon guesses.
The choice of representative occurs only in the marginal-law statement.
All step bounds have already been proved for every representing register
bank, including the actual bank retained from the preceding update. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall UnknownLength
variable {O I W n cap w v : ℕ} {τ : ℚ} {a : ProgramRecipe O I W τ}

def RegisterMachine.represent (m : RegisterMachine a n cap w v) (s : Option (Frame n a.K cap a.B)) :
    Option (StoredFrame n a.K cap a.B w) :=
  by classical exact if h:∃z,m.dec z=s then h.choose else none

def RegisterMachine.childUpdate (m : RegisterMachine a n cap w v) (q t S peak : ℕ)
    (st : ClockPC (Window a.K)×Option (Frame n a.K cap a.B)) (x : Record n) :=
  m.nextCharge q t S peak st.1 (m.represent st.2) x

theorem RegisterMachine.supported_update (m : RegisterMachine a n cap w v) (P : Record n→Prop)
    (A H q N t S peak : ℕ) (model : m.Model P A H) (positive : 0<q) (fit : N<2^q)
    (ss : List (Window a.K×Request)) (xs : List (Record n)) (x : Record n) (source : ∀y∈xs++[x],P y)
    (commands : ∀row∈ss,m.Command A (.boundary row.1))
    (room : (xs.length+2)*A<2^w)
    (guards : val m.one<2^m.guardWidth ∧ A<2^m.guardWidth ∧ (xs.length+1)*A<2^m.guardWidth ∧ m.S<2^m.guardWidth) :
    let colors:=packedColorTree n a.seedTime (outerRowSlots a.seedTime)
    let M:=fairCopy (a.code (cap:=cap) m.units) (frameGuard m.guardWidth) colors ss N t
    ∀st∈(M.read M.start xs).support,
      let law:=m.childUpdate q t S peak st x
      law.map MeteredChild.value=M.step st x ∧ ∀r∈law.support,r.stored=S ∧
        r.work≤(1+ss.length)*(6*q)+m.arrivalBill+ss.length*(m.boundaryBill H+m.cursorBill)+
          (1+ss.length)*(a.K*cap+a.K)*((t+1)*(2*(6*(m.rateWidth+1)+1))) ∧ r.peak=peak:=by
  classical
  intro colors M st h law
  have add : (xs.length+1)*A<2^w:= (Nat.mul_le_mul_right _ (by omega : xs.length+1≤xs.length+2)).trans_lt room
  have safe : xs.length*A<2^m.guardWidth:=(Nat.mul_le_mul_right _ (Nat.le_succ _)).trans_lt guards.2.2.1
  obtain ⟨⟨s,eq,well⟩,clock,count,act⟩:=m.reached_condition P A H q N t model fit ss xs
    (fun z hz=>source z (List.mem_append_left _ hz)) commands add ⟨guards.1,guards.2.1,safe,guards.2.2.2⟩ st h
  have possible : ∃z,m.dec z=st.2:=⟨s,eq⟩
  have repr : m.dec (m.represent st.2)=st.2:=by simp only [represent,dif_pos possible];exact possible.choose_spec
  have valid : m.valid P A (xs.length*A) (m.represent st.2):=by unfold valid at *;simpa only [repr,eq] using well
  have jump:=m.next_charge P A H (xs.length*A) q S peak N t model st.1 positive clock (m.represent st.2) valid x
    (source x (by simp)) act (by simpa only [Nat.add_mul] using room)
    ⟨guards.1,guards.2.1,by simpa only [Nat.add_mul,one_mul] using guards.2.2.1,guards.2.2.2⟩ ss
  constructor
  · change (m.nextCharge q t S peak st.1 (m.represent st.2) x).map MeteredChild.value=M.step st x
    calc
      _=M.step (st.1,m.dec (m.represent st.2)) x:=jump.1
      _=M.step st x:=by rw [repr];exact congrArg (fun y=>M.step y x) (show (st.1,st.2)=st from by cases st;rfl)
  · intro r hr
    have done:=jump.2 r hr
    refine ⟨done.1,done.2.1.trans ?_,done.2.2⟩
    gcongr

end MatchingPTAS.Resources.Serial
