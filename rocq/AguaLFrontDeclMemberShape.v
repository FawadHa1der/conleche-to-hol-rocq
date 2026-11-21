(** Every original declaration member result has all eight payload slots.
    Only the actual levelParams branch can replace the list pointer. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFrontDeclMemberPayloadCode.
Import ListNotations X64Words AguaL AguaLStage AguaLFrontDeclMemberPayloadCode.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclMemberShape.
Local Opaque word byte U W eqb invoke exec.
Theorem decl_member_shape p fuel name s position key start n ps ty value hint height flags returned final:
 lookup p name=Some exactDeclMemberPayload->
 invoke p(exec p(Datatypes.S fuel))name[position;key;start;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 List.length returned=8%nat /\
 (nth 2 returned(W 0)=ps \/key=W 31 /\nth 2 returned(W 0)=start).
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
 all:injection Run as Returned Final;subst returned final;split;[reflexivity|].
 all:first[left;reflexivity|right;split;[apply eqb_spec;assumption|reflexivity]].
Qed.
End AguaLFrontDeclMemberShape.
Print Assumptions AguaLFrontDeclMemberShape.decl_member_shape.
