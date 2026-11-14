(** Full actual skip_braced invocation at finite input-sized depth. The
    exact machine-word nesting counter and structural string skips remain
    part of the result; the caller's complete state is restored. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontStrCloseCode AguaLFrontBracedCode AguaLFrontBracedLoop.
Import ListNotations X64Words AguaL AguaLFrontStrCloseCode AguaLFrontBracedCode AguaLFrontBracedLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontBracedInvocation.
Definition bracedOutput signal:=match signal with Returned values=>values|_=>[W 0]end.
Definition bracedValue m index depth:=match bracedFuel(2+2*List.length(bytes m 243))
 (State m(localsInit[index;depth]))with Some(signal,_)=>bracedOutput signal|None=>[W 0]end.
Local Opaque word byte U W bracedFuel bracedLoop.
Theorem braced_complete p fuel name closeName s index depth:
 lookup p name=Some(exactSkipBraced closeName) ->lookup p closeName=Some(exactStrClose stringCloseClasses) ->
 (2*List.length(bytes(heap s)243)+1<fuel)%nat ->
 invoke p(exec p fuel)name[index;depth]s=Ok(bracedValue(heap s)index depth,s).
Proof.
 intros Name Close Enough;destruct fuel as[|fuel];[lia|].
 set(start:=State(heap s)(localsInit[index;depth])).
 destruct(braced_loop_complete p(Datatypes.S fuel)closeName start Close ltac:(cbn[start heap];lia))
 as[q[t[Loop[Model[Memory Kind]]]]].
 destruct(braced_loop_complete p(2+2*List.length(bytes(heap s)243))closeName start Close ltac:(cbn[start heap];lia))
 as[r[last[CanonicalRun[CanonicalModel[CanonicalMemory CanonicalKind]]]]].
 destruct(braced_fuel_unique _ _ start q t r last Model CanonicalModel)as[Signal Same].
 unfold bracedValue;fold start;rewrite CanonicalModel;subst r.
 unfold invoke;rewrite Name.
 change(bind(step p(exec p fuel)(bracedEntry closeName)start)
 (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=Ok(bracedOutput q,s)).
 unfold bracedEntry;cbn[step].
 change(step p(exec p fuel)(bracedLoop closeName)start=Ok(q,t))in Loop.
 rewrite Loop;destruct q;cbn[bind bracedOutput retVal];[|contradiction|].
 all:cbn[bracedFail step evalArgs evalE bind retVal];rewrite Memory;destruct s;reflexivity.
Qed.
Theorem braced_finite p name closeName s index depth:
 lookup p name=Some(exactSkipBraced closeName) ->lookup p closeName=Some(exactStrClose stringCloseClasses) ->
 invoke p(exec p(2+2*List.length(bytes(heap s)243)))name[index;depth]s=Ok(bracedValue(heap s)index depth,s).
Proof. intros;apply(braced_complete p _ name closeName);try assumption;lia. Qed.
End AguaLFrontBracedInvocation.
Print Assumptions AguaLFrontBracedInvocation.braced_finite.
