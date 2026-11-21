(** Metadata slots untouched by a field retain their exact caller values.
    The proof extracts real calls and their saved locals, without assuming
    a decoded payload or a result for any callee. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFrontDeclMemberPayloadCode.
Import ListNotations X64Words AguaL AguaLStage AguaLFrontDeclMemberPayloadCode.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclMemberMetadataFrame.
Local Opaque word byte U W eqb invoke exec.
Ltac member_metadata_calls Run:=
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
Theorem decl_member_hint_frame p fuel name s position key start n ps ty value hint height flags returned final:
 lookup p name=Some exactDeclMemberPayload->key<>W 15->
 invoke p(exec p(Datatypes.S fuel))name[position;key;start;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 nth 5 returned(W 0)=hint/\nth 6 returned(W 0)=height.
Proof.
 intros Lookup Other Run;assert(Key:eqb key(W 15)=false)by(apply eqb_false;exact Other).
 unfold invoke at 1 in Run;rewrite Lookup in Run.
 cbn[exactDeclMemberPayload body exec declMemberPayloadBody step evalC evalCmp evalE evalArgs bind locals localsInit nth]in Run.
 member_metadata_calls Run.
 all:try discriminate.
 all:injection Run as Returned Final;subst returned final;try solve[split;reflexivity];exfalso;congruence.
Qed.
Theorem decl_member_flag_frame p fuel name s position key start n ps ty value hint height flags returned final:
 lookup p name=Some exactDeclMemberPayload->key<>W 26->key<>W 54->key<>W 28->
 invoke p(exec p(Datatypes.S fuel))name[position;key;start;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 nth 7 returned(W 0)=flags.
Proof.
 intros Lookup Unsafe Safety Quotient Run.
 assert(NoUnsafe:eqb key(W 26)=false)by(apply eqb_false;exact Unsafe).
 assert(NoSafety:eqb key(W 54)=false)by(apply eqb_false;exact Safety).
 assert(NoQuotient:eqb key(W 28)=false)by(apply eqb_false;exact Quotient).
 unfold invoke at 1 in Run;rewrite Lookup in Run.
 cbn[exactDeclMemberPayload body exec declMemberPayloadBody step evalC evalCmp evalE evalArgs bind locals localsInit nth]in Run.
 member_metadata_calls Run.
 all:try discriminate.
 all:injection Run as Returned Final;subst returned final;try reflexivity;exfalso;rewrite ?NoUnsafe,?NoSafety,?NoQuotient in *;congruence.
Qed.
End AguaLFrontDeclMemberMetadataFrame.
Print Assumptions AguaLFrontDeclMemberMetadataFrame.decl_member_hint_frame.
Print Assumptions AguaLFrontDeclMemberMetadataFrame.decl_member_flag_frame.
