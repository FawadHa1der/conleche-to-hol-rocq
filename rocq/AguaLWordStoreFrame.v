(** A checked finite write footprint retains every other word array,
    every capacity, all bytes and all globals. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLHeapUpdateDomains.
Import ListNotations X64Words AguaL AguaLBceState AguaLHeapUpdateDomains.
Unset Implicit Arguments.
Module AguaLWordStoreFrame.
Record WordStoreFrame(allowed:list nat)m final:Prop:={
 word_store_arrays:forall a,~In(arr a)allowed->words final a=words m a;
 word_store_sizes:forall a,List.length(words final a)=List.length(words m a);
 word_store_bytes:forall a,AguaL.bytes final a=AguaL.bytes m a;
 word_store_globals:forall a,globals final a=globals m a
}.
Lemma word_store_refl allowed m:WordStoreFrame allowed m m.
Proof. constructor;intros;reflexivity. Qed.
Lemma word_store_trans allowed a b c:WordStoreFrame allowed a b->WordStoreFrame allowed b c->WordStoreFrame allowed a c.
Proof.
 intros[A AS AB AG][B BS BB BG];constructor;intros.
 - rewrite B,A by assumption;reflexivity.
 - rewrite BS,AS;reflexivity.
 - rewrite BB,AB;reflexivity.
 - rewrite BG,AG;reflexivity.
Qed.
Lemma word_store_write allowed m a i v:In a allowed->WordStoreFrame allowed m(set64 m(tier0 a)i v).
Proof.
 intro Member;constructor.
 - intros b Other;apply(word_update_other(set64_heap_update m(tier0 a)i v));intro Same;subst b;apply Other;exact Member.
 - intro b;apply size_set64.
 - intro b;reflexivity.
 - intro b;reflexivity.
Qed.
Fixpoint wordStoreSafeb(allowed:list nat)(calls:string->bool)c:=match c with
 |Skip|Assign _ _|Break|Return _|Stop _|Scan8 _ _ _ _ _=>true
 |St64 a _ _=>existsb(Nat.eqb a)allowed
 |Seq a b|Ite _ a b=>wordStoreSafeb allowed calls a&&wordStoreSafeb allowed calls b
 |While _ a=>wordStoreSafeb allowed calls a
 |Call _ name _=>calls name
 |_=>false end.
Definition WordStoreClosed allowed calls p:=forall name fd,calls name=true->lookup p name=Some fd->wordStoreSafeb allowed calls(body fd)=true.
Definition wordStoreProgramb allowed calls(p:program):=forallb(fun entry=>negb(calls(fst entry))||wordStoreSafeb allowed calls(body(snd entry)))p.
Theorem word_store_program_closed allowed calls p:wordStoreProgramb allowed calls p=true->WordStoreClosed allowed calls p.
Proof.
 induction p as[|[name fd]rest IH];intros Program selected found Allowed Lookup;[discriminate|].
 cbn[wordStoreProgramb forallb fst snd]in Program;apply andb_true_iff in Program as[Head Tail].
 cbn[lookup]in Lookup;destruct(String.eqb selected name)eqn:Equal.
 - apply String.eqb_eq in Equal;subst selected;injection Lookup as Same;subst found;rewrite Allowed in Head;exact Head.
 - exact(IH Tail selected found Allowed Lookup).
Qed.
End AguaLWordStoreFrame.
Print Assumptions AguaLWordStoreFrame.word_store_program_closed.
