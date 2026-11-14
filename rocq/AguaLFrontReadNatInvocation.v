(** The exact numeric reader returns its canonical finite-word value once
    given a bounded endpoint and sufficient scalar-loop fuel. The actual
    long-number sentinel is retained, without identifying it with a Nat. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontReadNatCode
 AguaLFrontReadNatExecution AguaLFrontReadNatValue AguaLFrontReadNatBodyComplete.
Import ListNotations X64Words AguaL AguaLFrontReadNatCode
 AguaLFrontReadNatExecution AguaLFrontReadNatValue AguaLFrontReadNatBodyComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontReadNatInvocation.
Local Opaque word byte U W add sub readNatValue.
Theorem read_nat_invocation_complete p fuel name s index ending:
 lookup p name=Some exactReadNat ->
 U ending<=Z.of_nat(List.length(bytes(heap s)243)) ->
 (Z.to_nat(U ending-U index)<fuel)%nat ->
 invoke p(exec p fuel)name[index;ending]s=Ok([readNatValue(heap s)index ending],s).
Proof.
 intros Lookup Size Enough;destruct fuel as[|fuel];[lia|].
 destruct(read_nat_body_complete p fuel(State(heap s)(localsInit[index;ending]))Size Enough)as[q[t Run]].
 destruct(read_nat_body p fuel(State(heap s)(localsInit[index;ending]))q t eq_refl Run)
 as[value[Model[Signal Heap]]].
 apply read_nat_model_value in Model;cbn[heap locals localsInit nth]in Model;subst value q.
 unfold invoke;rewrite Lookup.
 change(bind(step p(exec p fuel)readNatBody(State(heap s)(localsInit[index;ending])))
 (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=
 Ok([readNatValue(heap s)index ending],s)).
 rewrite Run;cbn[bind retVal];rewrite Heap;destruct s;reflexivity.
Qed.
End AguaLFrontReadNatInvocation.
Print Assumptions AguaLFrontReadNatInvocation.read_nat_invocation_complete.
