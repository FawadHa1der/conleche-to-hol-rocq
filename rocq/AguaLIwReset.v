(** Source-only selective reset semantics. The original iw_reset writes only
    CTL[200]; this is not a scratch-epoch reset and not a whole-heap frame. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLStage.
Import ListNotations X64Words AguaL AguaLStage.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLIwReset.
Definition iwResetBody:=St64 1(Const(W 200))(Const(W 0)).
Definition exactIwReset:=FunDecl 0 0 iwResetBody.
Definition iwResetMemory m:=set64 m(tier0 1)(W 200)(W 0).
Local Opaque U W set64 bound.
Theorem execution p fuel name s values final:
 lookup p name=Some exactIwReset->
 invoke p(exec p fuel)name[]s=Ok(values,final)->
 values=[]/\final=State(iwResetMemory(heap s))(locals s)/\
 bound(W 200)(words(heap s)(tier0 1))=true.
Proof.
 intros Lookup Run.
 destruct(@invoke_body p(exec p fuel)name exactIwReset[]s values final Lookup Run)
  as(signal & last & Body & Values & Final).
 destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)iwResetBody(State(heap s)(localsInit[]))=Ok(signal,last))in Body.
 cbn[iwResetBody step evalE bind heap]in Body.
 destruct(bound(W 200)(words(heap s)(tier0 1)))eqn:Bound;[|discriminate].
 injection Body as Signal Last;subst signal last.
 cbn[retVal]in Values;rewrite Final;split;[exact Values|split;reflexivity].
Qed.
Theorem complete p fuel name s:
 lookup p name=Some exactIwReset->bound(W 200)(words(heap s)(tier0 1))=true->
 invoke p(exec p(Datatypes.S fuel))name[]s=
 Ok([],State(iwResetMemory(heap s))(locals s)).
Proof.
 intros Lookup Bound;unfold invoke;rewrite Lookup.
 cbn[exactIwReset body exec iwResetBody step evalE bind heap];rewrite Bound;reflexivity.
Qed.
End AguaLIwReset.
Print Assumptions AguaLIwReset.execution.
Print Assumptions AguaLIwReset.complete.
