(** Ordered source dispatch chooses exactly the first matching physical
    operation pin, and executes that original allocation/store branch. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLNatDepsBranch.
Import ListNotations X64Words X64CompilerBin AguaL AguaLNatDepsBranch.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLNatDepsDispatch.
Fixpoint dispatch allocName arms:=match arms with
 |[]=>Return[Const(W 0);Const(W 0)]
 |(index,indices)::rest=>Seq(Ite(Compare Eq(Var 0)(Var index))(branch allocName indices)Skip)(dispatch allocName rest)
 end.
Fixpoint choose s(arms:list(nat*list nat)):=match arms with
 |[]=>None
 |(index,indices)::rest=>if eqb(locals s 0)(locals s index)then Some indices else choose s rest
 end.
Local Opaque U W eqb branch.
Theorem execution p k allocName arms s signal final:
 step p k(dispatch allocName arms)s=Ok(signal,final)->
 (choose s arms=None/\signal=Returned[W 0;W 0]/\final=s)\/
 exists indices,choose s arms=Some indices/\step p k(branch allocName indices)s=Ok(signal,final).
Proof.
 induction arms as[|[index indices]rest IH];intro Run.
 - cbn[dispatch step evalArgs evalE bind]in Run;injection Run as Signal Final.
   left;exact(conj eq_refl(conj(eq_sym Signal)(eq_sym Final))).
 - cbn[dispatch step evalC evalE evalCmp bind]in Run.
   destruct(eqb(locals s 0)(locals s index))eqn:Equal;cbn[step bind]in Run.
   + destruct(step p k(branch allocName indices)s)as[[selected middle]|failure]eqn:Branch;cbn[bind]in Run;[|discriminate].
     destruct(AguaLNatDepsBranch.returns p k allocName indices s selected middle Branch)as[values Selected];subst selected.
     injection Run as Signal Final;subst signal final.
     right;exists indices;split;[cbn[choose];rewrite Equal;reflexivity|exact Branch].
   + destruct(IH Run)as[[Choice[Signal Final]]|[selected[Choice Branch]]].
     * left;split;[cbn[choose];rewrite Equal;exact Choice|exact(conj Signal Final)].
     * right;exists selected;split;[cbn[choose];rewrite Equal;exact Choice|exact Branch].
Qed.
End AguaLNatDepsDispatch.
Print Assumptions AguaLNatDepsDispatch.execution.
