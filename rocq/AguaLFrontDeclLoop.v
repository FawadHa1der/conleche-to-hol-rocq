(** Finite exact execution of the common declaration loop. The separate
    reader budget is discharged by the actual emitted scanner invocations. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontDeclCode AguaLFrontDeclFields AguaLFrontDeclIteration AguaLFrontMemberTotal.
Import ListNotations X64Words AguaL AguaLFrontDeclCode AguaLFrontDeclFields AguaLFrontDeclIteration AguaLFrontMemberTotal.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclLoop.
Definition DeclCalls p memberName fields read m budget:=forall fuel s,
 (budget<=fuel)%nat->heap s=m->
 invoke p(exec p fuel)memberName[locals s 0%nat;locals s 1%nat]s=
 Ok(nextMemberValue m(locals s 0%nat)(locals s 1%nat),s) /\
 DeclReads p(exec p fuel)fields read(declMemberState s).
Fixpoint declLoopFuel count read fields required s:=match count with
 |O=>None
 |Datatypes.S count=>let '(q,next):=declIterationModel read fields required s in
  match q with Normal=>declLoopFuel count read fields required next
  |Returned values=>Some(values,next)|Broke=>None end end.
Local Opaque word U W eqb declIterationModel.
Theorem decl_loop_complete p memberName fields required read m budget count fuel s values last:
 DeclCalls p memberName fields read m budget->heap s=m->
 (count+budget<=fuel)%nat->declLoopFuel count read fields required s=Some(values,last)->
 exec p fuel(declLoop memberName fields required)s=Ok(Returned values,last).
Proof.
 intros Calls;revert fuel s;induction count as[|count IH];intros fuel s Heap Enough Model;[discriminate|].
 destruct fuel as[|fuel];[lia|].
 destruct(Calls fuel s ltac:(lia)Heap)as[Member Readers];rewrite <-Heap in Member.
 pose proof(decl_iteration p(exec p fuel)memberName read fields required s Member Readers)as Iteration.
 change(step p(exec p fuel)(declLoop memberName fields required)s=Ok(Returned values,last)).
 unfold declLoop;cbn[step evalC evalE evalCmp bind];rewrite eqb_refl;cbn[bind].
 rewrite Iteration;cbn[declLoopFuel]in Model.
 pose proof(decl_iteration_heap read fields required s)as SameHeap.
 destruct(declIterationModel read fields required s)as[q next];destruct q;cbn[bind]in *;try discriminate.
 - cbn in SameHeap;apply IH;[congruence|lia|exact Model].
 - inversion Model;reflexivity.
Qed.
Lemma decl_loop_heap count read fields required s values last:
 declLoopFuel count read fields required s=Some(values,last)->heap last=heap s.
Proof.
 revert s;induction count as[|count IH];intros s Model;[discriminate|].
 cbn[declLoopFuel]in Model;pose proof(decl_iteration_heap read fields required s)as Frame.
 destruct(declIterationModel read fields required s)as[q next];destruct q;try discriminate.
 - specialize(IH next Model);cbn in Frame;congruence.
 - inversion Model;subst;exact Frame.
Qed.
End AguaLFrontDeclLoop.
Print Assumptions AguaLFrontDeclLoop.decl_loop_complete.
