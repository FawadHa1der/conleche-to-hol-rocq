(** Native-operation pin guards preserve exact booleans at equal reads. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex CachedNatPins CachedWfPins CachedViewGuards.
Unset Implicit Arguments.
Module CachedViewNatPins.
Section Reads.
Variables(a b:SourceIndex.Indexed).
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem guard c:CachedNatPins.guard a c=CachedNatPins.guard b c.
Proof.
 unfold CachedNatPins.guard;rewrite(proj1(CachedViewGuards.literals a b Read));repeat rewrite Read.
 assert(All:forall ns,forallb(fun n=>match SourceIndex.find a n with
 |Some(CIDefn cv _ _)=>match cv_lparams cv with nil=>true|_=>false end|_=>false end)ns=
 forallb(fun n=>match SourceIndex.find b n with
 |Some(CIDefn cv _ _)=>match cv_lparams cv with nil=>true|_=>false end|_=>false end)ns).
 { intro ns;apply CachedWfPins.all_equal;intro n;rewrite Read;reflexivity. }
 rewrite All;reflexivity.
Qed.
Theorem cod c e:CachedNatPins.cod a c e=CachedNatPins.cod b c e.
Proof. unfold CachedNatPins.cod;rewrite Read;reflexivity. Qed.
Theorem pinned c ty:CachedNatPins.pinned a c ty=CachedNatPins.pinned b c ty.
Proof.
 unfold CachedNatPins.pinned;destruct(Name_eqb c CoreNative.CoreNative.natPredName);destruct ty;try reflexivity.
 - rewrite cod;reflexivity.
 - destruct ty2;try reflexivity;rewrite cod;reflexivity.
Qed.
Theorem stored c:CachedNatPins.stored a c=CachedNatPins.stored b c.
Proof.
 unfold CachedNatPins.stored;rewrite Read;destruct(SourceIndex.find b c)as[ci|];[destruct ci|];try reflexivity.
 rewrite pinned;reflexivity.
Qed.
Theorem dependencies ns:forallb(CachedNatPins.stored a)ns=forallb(CachedNatPins.stored b)ns.
Proof. apply CachedWfPins.all_equal;apply stored. Qed.
End Reads.
End CachedViewNatPins.
Print Assumptions CachedViewNatPins.guard.
Print Assumptions CachedViewNatPins.dependencies.
