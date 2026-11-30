(** Complete original name_rec_pre execution recognizes the exact decoded
    source suffix and returns a handle denoting its source parent. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLFirstCallAccepted
 AguaLArenaNameGraph AguaLArenaNameRecProjection AguaLArenaLevelColumnCode AguaLArenaHandleTagTable
 AguaLFrontNameMeaning AguaLFrontNameReadbackView AguaLExprViewCode AguaLNameRecPrefixCode
 AguaLNameRecPool AguaLNameRecHead AguaLNameRecString AguaLNameRecCases.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted
 AguaLArenaNameGraph AguaLArenaNameRecProjection AguaLArenaLevelColumnCode AguaLArenaHandleTagTable
 AguaLFrontNameMeaning AguaLFrontNameReadbackView AguaLExprViewCode AguaLNameRecPrefixCode
 AguaLNameRecPool AguaLNameRecHead AguaLNameRecString AguaLNameRecCases.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLNameRecPrefix.
Definition NameRecResult m name returned:=match name with
 |Syntax.NStr owner component=>if Syntax.NameComponent_eqb component[114%nat;101%nat;99%nat]
  then exists parent,returned=[W 1;parent]/\FrontNameMeaning m parent owner else returned=[W 0;W 0]
 |_=>returned=[W 0;W 0]end.
Local Opaque U W exec invoke.
Theorem name_rec_prefix p fuel s h name returned final:
 lookup p "name_rec_pre"=Some(exactNameRecPrefix arenaTagTable)->FrontNameMeaning(heap s)h name->
 invoke p(exec p fuel)"name_rec_pre"[h]s=Ok(returned,final)->final=s/\NameRecResult(heap s)name returned.
Proof.
 intros Lookup Meaning Run;destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactNameRecPrefix arenaTagTable)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 change(step p(exec p fuel)(nameRecHead arenaTagTable nameRecCases)(State(heap s)(localsInit[h]))=Ok(signal,last))in Body.
 apply name_rec_head in Body.
 destruct(name_readback_view(heap s)h name Meaning)as[node[View Source]].
 destruct(name_rec_projection(heap s)h node View)as[Tag Payload].
 destruct(name_rec_cases p(exec p fuel)(exprViewState arenaTagTable(State(heap s)(localsInit[h])))node signal last
  ltac:(cbn[exprViewState setLoc locals heap Nat.eqb localsInit nth];exact Tag)Body)as[Heap Signal].
 subst final;rewrite Heap;split;[destruct s;reflexivity|].
 rewrite Signal in Returned;cbn[retVal exprViewState setLoc locals heap Nat.eqb localsInit nth]in Returned.
 destruct node as[|parent bytes|parent number];destruct name as[|owner component|owner num];cbn[NameSourcePayload]in Source;try contradiction;
 cbn[NameRecResult];try exact Returned.
 destruct Source as[Bytes ParentMeaning];cbn[NameRecPayload]in Payload;destruct Payload as[Parent Component].
 unfold nameRecReply in Returned;rewrite rec_pool_match,Component,Bytes in Returned.
 destruct(Syntax.NameComponent_eqb component[114%nat;101%nat;99%nat])eqn:Match;[|exact Returned].
 rewrite Parent in Returned;exists parent;split;[exact Returned|exact ParentMeaning].
Qed.
End AguaLNameRecPrefix.
Print Assumptions AguaLNameRecPrefix.name_rec_prefix.
