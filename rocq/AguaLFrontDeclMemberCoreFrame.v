(** Every successful actual member call preserves the other declaration
    core slots. The result follows from its control flow and real calls,
    without assuming any result from those calls. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFrontDeclMemberPayloadCode AguaLFrontDeclMemberShape.
Import ListNotations X64Words AguaL AguaLStage AguaLFrontDeclMemberPayloadCode AguaLFrontDeclMemberShape.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclMemberCoreFrame.
Local Opaque word byte U W eqb invoke exec.
Theorem decl_member_core_frame p fuel name s position key start n ps ty value hint height flags returned final:
 lookup p name=Some exactDeclMemberPayload->
 invoke p(exec p(Datatypes.S fuel))name[position;key;start;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 (nth 1 returned(W 0)=n \/key=W 34)/\
 (nth 3 returned(W 0)=ty \/key=W 61)/\
 (nth 4 returned(W 0)=value \/key=W 65).
Proof.
 intros Lookup Run;unfold invoke at 1 in Run;rewrite Lookup in Run.
 cbn[exactDeclMemberPayload body exec declMemberPayloadBody step evalC evalCmp evalE evalArgs bind locals localsInit nth]in Run.
 repeat multimatch type of Run with
 |context[if ?test then _ else _]=>destruct test eqn:?;
  cbn[bind step evalC evalCmp evalE evalArgs locals localsInit nth setLocs setLoc heap Nat.eqb hd tl retVal]in Run
 |context[invoke ?program ?interpreter ?callee ?args ?ready]=>
  let Call:=fresh "Call"in let Saved:=fresh "Saved"in
  let vs:=fresh "vs"in let hm:=fresh "hm"in let ls:=fresh "ls"in let error:=fresh "error"in
  destruct(invoke program interpreter callee args ready)as[[vs[hm ls]]|error]eqn:Call;
  cbn[bind]in Run;[|discriminate];
  pose proof(@invoke_locals program interpreter callee args ready vs(State hm ls)Call)as Saved;
  cbn[locals]in Saved;subst ls;
  cbn[bind step evalC evalCmp evalE evalArgs locals localsInit nth setLocs setLoc heap Nat.eqb hd tl retVal]in Run
 end.
 all:try discriminate.
 all:injection Run as Returned Final;subst returned final;repeat split;
  first[left;reflexivity|right;apply eqb_spec;assumption].
Qed.
Theorem decl_member_parameter_frame p fuel name s position key start n ps ty value hint height flags returned final:
 lookup p name=Some exactDeclMemberPayload->key<>W 31->
 invoke p(exec p(Datatypes.S fuel))name[position;key;start;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 nth 2 returned(W 0)=ps.
Proof.
 intros Lookup Key Run.
 destruct(decl_member_shape p fuel name s position key start n ps ty value hint height flags returned final Lookup Run)
 as[_[Saved|[Changed _]]];[exact Saved|contradiction].
Qed.
Theorem decl_member_core_unchanged p fuel name s position key start n ps ty value hint height flags returned final:
 lookup p name=Some exactDeclMemberPayload->
 key<>W 34->key<>W 61->key<>W 65->
 invoke p(exec p(Datatypes.S fuel))name[position;key;start;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 nth 1 returned(W 0)=n/\nth 3 returned(W 0)=ty/\nth 4 returned(W 0)=value.
Proof.
 intros Lookup Name TypeValue Value Run.
 destruct(decl_member_core_frame p fuel name s position key start n ps ty value hint height flags returned final Lookup Run)
 as[N[T V]];tauto.
Qed.
End AguaLFrontDeclMemberCoreFrame.
Print Assumptions AguaLFrontDeclMemberCoreFrame.decl_member_core_frame.
