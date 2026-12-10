(** Source-only candidate: the actual embedded While of pool_copy0/Fn1314.
    The model performs the remaining ordered checked-source copies; success
    derives each real load/store effect. This is not a callable copy0Loop
    function and does not yet compose pool_alloc0 or prove copied-query,
    promotion, reset, termination, or native correspondence. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceState
 AguaLArenaMemory AguaLArenaSlots AguaLArenaPool AguaLFrontIdGet AguaCheckerSourcePart041.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceState
 AguaLArenaMemory AguaLArenaSlots AguaLArenaPool AguaLFrontIdGet.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPoolCopy0Loop.

Definition copy0Body :=
 Seq(St64T 0(Const(W 0))(Binary BAdd(Var 2)(Var 3))
   (Ld64T 0(Binary BShr(Binary BAdd(Var 0)(Var 3))(Const(W 40)))
     (Binary BAnd(Binary BAdd(Var 0)(Var 3))(Const(W 1099511627775)))))
 (Assign 3(Binary BAdd(Var 3)(Const(W 1)))).
Definition copy0Loop := While(Compare Ult(Var 3)(Var 1))copy0Body.
Definition poolCopy0Body :=
 Seq(Call[2%nat]"pool_alloc0"[Var 1])(Seq copy0Loop(Return[Var 2])).
Definition exactPoolCopy0 := FunDecl 2 4 poolCopy0Body.
Theorem pool_copy0_literal : exactPoolCopy0=AguaCheckerSourceFn1314.
Proof. reflexivity. Qed.

(** Ordered reads use the current heap, matching upstream cp0W even if
    source/destination overlap. No unproved disjointness is introduced. *)
Definition copy0Cell m q o j :=
 set64 m(tier0 0)(add q j)(poolRead m(add o j)).
Fixpoint copy0Words count m q o j := match count with
 | O=>m
 | Datatypes.S count=>copy0Words count(copy0Cell m q o j)q o(add j(W 1))
 end.
Definition cp0W m q o length j :=
 copy0Words(Z.to_nat(U length-U j))m q o j.
Definition copy0At s :=
 cp0W(heap s)(locals s 2)(locals s 0)(locals s 1)(locals s 3).
Definition Copy0Frame s t := forall x,x<>3%nat -> locals t x=locals s x.
Definition copy0Load m o j :=
 ld64 m(tierA 0(poolTier(add o j)))(poolIndex(add o j)).
Local Opaque word byte U W add sub ld64 set64 bound poolTier poolIndex.

Lemma copy0_increment length j : U j<U length ->
 U(add j(W 1))=U j+1.
Proof.
 intro Inside;rewrite add_unsigned,one_unsigned;apply Z.mod_small.
 pose proof(U_range j);pose proof(U_range length);lia.
Qed.

Lemma cp0W_end m q o length j : U length<=U j ->
 cp0W m q o length j=m.
Proof.
 intro Done;unfold cp0W.
 replace(Z.to_nat(U length-U j))with 0%nat by lia.
 reflexivity.
Qed.

Lemma cp0W_step m q o length j : U j<U length ->
 cp0W m q o length j=
 cp0W(copy0Cell m q o j)q o length(add j(W 1)).
Proof.
 intro Inside;unfold cp0W.
 assert(Count:Z.to_nat(U length-U j)=Datatypes.S(Z.to_nat(U length-U(add j(W 1))))).
 { rewrite(copy0_increment length j Inside).
   rewrite <-Z2Nat.inj_succ by lia;f_equal;lia. }
 rewrite Count;reflexivity.
Qed.

Lemma copy0_load_value m o j value : copy0Load m o j=Ok value ->
 poolRead m(add o j)=value.
Proof.
 intro Load;unfold copy0Load in Load;unfold poolRead.
 exact(front_id_ld64 m(tierA 0(poolTier(add o j)))(poolIndex(add o j))value Load).
Qed.

(** The body theorem extracts the real checked load and destination bound;
    it does not take a supplied final heap or copied value as a premise. *)
Theorem copy0_body_success p k s signal t :
 step p k copy0Body s=Ok(signal,t) ->
 signal=Normal /\
 heap t=copy0Cell(heap s)(locals s 2)(locals s 0)(locals s 3) /\
 locals t 3=add(locals s 3)(W 1) /\ Copy0Frame s t.
Proof.
 intro Run.
 change(bind
   (bind(copy0Load(heap s)(locals s 0)(locals s 3))
    (fun value=>if bound(add(locals s 2)(locals s 3))(words(heap s)(tier0 0))
     then Ok(Normal,setHeap s(set64(heap s)(tier0 0)
       (add(locals s 2)(locals s 3))value))
     else Error OutOfBounds))
   (fun outcome=>let '(outSignal,after):=outcome in
    match outSignal with
    | Normal=>Ok(Normal,setLoc after 3(add(locals after 3)(W 1)))
    | _=>Ok(outSignal,after)
    end)=Ok(signal,t))in Run.
 destruct(copy0Load(heap s)(locals s 0)(locals s 3))as[value|error]eqn:Load;
 cbn[bind]in Run;[|discriminate].
 destruct(bound(add(locals s 2)(locals s 3))(words(heap s)(tier0 0)))eqn:Store;
 cbn[bind]in Run;[|discriminate].
 injection Run as Signal State;subst signal t.
 split;[reflexivity|split].
 - cbn[heap setLoc setHeap];unfold copy0Cell.
   rewrite(copy0_load_value _ _ _ _ Load);reflexivity.
 - split;[reflexivity|unfold Copy0Frame;intros x Other].
   cbn[locals setLoc setHeap];rewrite(proj2(Nat.eqb_neq _ _)Other);reflexivity.
Qed.

Lemma copy0_model_step s t : U(locals s 3)<U(locals s 1) ->
 heap t=copy0Cell(heap s)(locals s 2)(locals s 0)(locals s 3) ->
 locals t 3=add(locals s 3)(W 1) -> Copy0Frame s t ->
 copy0At s=copy0At t.
Proof.
 intros Inside Memory Counter Frame;unfold copy0At at 1.
 rewrite cp0W_step by exact Inside;unfold copy0At;rewrite Memory,Counter.
 unfold Copy0Frame in Frame;rewrite !Frame by discriminate;reflexivity.
Qed.

(** Successful execution of the exact embedded loop, at every fuel, has
    upstream cp0W's entire ordered-copy heap. Errors/OutOfFuel give no
    conclusion. The loop guard, not an assumed endpoint, ends the model. *)
Theorem copy0_loop_success p fuel s signal t :
 exec p fuel copy0Loop s=Ok(signal,t) ->
 signal=Normal /\ heap t=copy0At s /\ Copy0Frame s t.
Proof.
 revert s signal t;induction fuel as[|fuel IH];intros s signal t Run;
 [discriminate|].
 change(step p(exec p fuel)copy0Loop s=Ok(signal,t))in Run.
 unfold copy0Loop in Run;cbn[step evalC evalE evalCmp bind]in Run.
 destruct(U(locals s 3)<?U(locals s 1))eqn:Condition;cbn[bind]in Run.
 - apply Z.ltb_lt in Condition.
   destruct(step p(exec p fuel)copy0Body s)as[[bodySignal mid]|error]eqn:Body;
   cbn[bind]in Run;[|discriminate].
   destruct(copy0_body_success p(exec p fuel)s bodySignal mid Body)
     as[Signal[Memory[Counter Frame]]];subst bodySignal.
   change(exec p fuel copy0Loop mid=Ok(signal,t))in Run.
   destruct(IH mid signal t Run)as[Signal[Outcome Last]].
   split;[exact Signal|split].
   + rewrite(copy0_model_step s mid Condition Memory Counter Frame);exact Outcome.
   + unfold Copy0Frame in *;intros x Other;rewrite Last,Frame by exact Other;reflexivity.
 - apply Z.ltb_ge in Condition;injection Run as Signal State;subst signal t.
   split;[reflexivity|split].
   + unfold copy0At;rewrite cp0W_end by exact Condition;reflexivity.
   + unfold Copy0Frame;intros;reflexivity.
Qed.

End AguaLArenaPoolCopy0Loop.
Print Assumptions AguaLArenaPoolCopy0Loop.pool_copy0_literal.
Print Assumptions AguaLArenaPoolCopy0Loop.copy0_body_success.
Print Assumptions AguaLArenaPoolCopy0Loop.copy0_loop_success.
