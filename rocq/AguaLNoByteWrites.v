(** Syntactic byte-store exclusion preserves the actual source byte arrays
    through every statement and arbitrary recursive calls/loops. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLBceState AguaLHeapUpdateDomains.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLBceState AguaLHeapUpdateDomains.
Set Implicit Arguments.
Module AguaLNoByteWrites.

Fixpoint noByteWrites c := match c with
| St8 _ _ _=>false
| Seq a b | Ite _ a b=>noByteWrites a && noByteWrites b
| While _ a=>noByteWrites a
| _=>true end.
Definition programNoByteWrites (p:program) := forallb (fun entry=>noByteWrites (body (snd entry))) p.
Definition BytePreserved s t := forall a,bytes (heap t) a=bytes (heap s) a.
Definition ByteSound (k:stmt->state->result (signal*state)) :=
  forall c s r t,noByteWrites c=true -> k c s=Ok (r,t) -> BytePreserved s t.

Lemma byte_preserved_trans s t u : BytePreserved s t -> BytePreserved t u -> BytePreserved s u.
Proof. intros First Second a; rewrite Second,First; reflexivity. Qed.

Lemma lookup_no_byte_writes p name fd : programNoByteWrites p=true ->
  lookup p name=Some fd -> noByteWrites (body fd)=true.
Proof.
  induction p as [|[f g] p IH]; [discriminate|].
  cbn [programNoByteWrites forallb snd lookup]; rewrite andb_true_iff.
  intros [Head Tail] Lookup; destruct (String.eqb name f); [inversion Lookup; subst; exact Head|].
  exact (IH Tail Lookup).
Qed.

Lemma invoke_byte_preserved p k name args s values t :
  programNoByteWrites p=true -> ByteSound k ->
  invoke p k name args s=Ok (values,t) -> BytePreserved s t.
Proof.
  intros Program Sound Run; unfold invoke in Run.
  destruct (lookup p name) as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Run) as [[r u] [Body Result]]; inversion Result; subst values t.
  exact (Sound _ _ _ _ (@lookup_no_byte_writes p name fd Program Lookup) Body).
Qed.

Theorem step_no_byte_writes p k : programNoByteWrites p=true -> ByteSound k -> ByteSound (step p k).
Proof.
  intros Program Sound c; induction c as [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
    |es|xs f args|e|g e|a tier i e|dest di source si n|dest di source si n|x source i e classes|a tier i e];
    intros s r t No Run; cbn [noByteWrites] in No; cbn [step] in Run.
  - inversion Run; subst; intro a; reflexivity.
  - destruct (bind_ok Run) as [v [Value Result]]; inversion Result; subst; intro a; reflexivity.
  - discriminate.
  - destruct (bind_ok Run) as [j [Index Rest]]; destruct (bind_ok Rest) as [v [Value Result]].
    destruct (bound j (words (heap s) (tier0 a))); [|discriminate].
    inversion Result; subst; intro b; reflexivity.
  - apply andb_true_iff in No as [C D].
    destruct (bind_ok Run) as [[sig mid] [First Rest]].
    pose proof (IHc _ _ _ C First) as Keep.
    destruct sig.
    + eapply byte_preserved_trans; [exact Keep|apply IHd with (r:=r); assumption].
    + inversion Rest; subst; exact Keep.
    + inversion Rest; subst; exact Keep.
  - apply andb_true_iff in No as [C D].
    destruct (bind_ok Run) as [value [Condition Branch]]; destruct value;
      [apply IHc with (r:=r)|apply IHd with (r:=r)]; assumption.
  - destruct (bind_ok Run) as [value [Condition Branch]]; destruct value.
    + destruct (bind_ok Branch) as [[sig mid] [Body Rest]].
      pose proof (IHc _ _ _ No Body) as Keep.
      destruct sig.
      * eapply byte_preserved_trans; [exact Keep|apply Sound with (c:=While b c) (r:=r); assumption].
      * inversion Rest; subst; exact Keep.
      * inversion Rest; subst; exact Keep.
    + inversion Branch; subst; intro a; reflexivity.
  - inversion Run; subst; intro a; reflexivity.
  - destruct (bind_ok Run) as [vs [Values Result]]; inversion Result; subst; intro a; reflexivity.
  - destruct (bind_ok Run) as [vs [Args Rest]]; destruct (bind_ok Rest) as [[rs mid] [Call Result]].
    inversion Result; subst; intro a; rewrite setLocs_heap.
    exact (@invoke_byte_preserved p k f vs s rs mid Program Sound Call a).
  - destruct (bind_ok Run) as [v [Value Impossible]]; discriminate.
  - destruct (bind_ok Run) as [v [Value Result]]; inversion Result; subst; intro a; reflexivity.
  - destruct (bind_ok Run) as [u [Tier Rest0]]; destruct (bind_ok Rest0) as [j [Index Rest1]];
      destruct (bind_ok Rest1) as [v [Value Result]].
    destruct (bound j (words (heap s) (tierA a u))); [|discriminate].
    inversion Result; subst; intro b; reflexivity.
  - destruct (bind_ok Run) as [d [Dest Rest0]]; destruct (bind_ok Rest0) as [i [Index Rest1]];
      destruct (bind_ok Rest1) as [a [Source Rest2]]; destruct (bind_ok Rest2) as [j [Start Rest3]];
      destruct (bind_ok Rest3) as [v [Count Result]].
    destruct (blockBound i v (words (heap s) d) && blockBound j v (words (heap s) a)); [|discriminate].
    inversion Result; subst; exact (word_update_bytes (copy64_heap_update (Z.to_nat (U v)) (heap s) d i a j)).
  - destruct (bind_ok Run) as [d [Dest Rest0]]; destruct (bind_ok Rest0) as [i [Index Rest1]];
      destruct (bind_ok Rest1) as [j [Start Rest2]]; destruct (bind_ok Rest2) as [v [Count Result]].
    destruct (blockBound i v (words (heap s) d) && blockBound j v (src8 (heap s) source)); [|discriminate].
    inversion Result; subst; exact (word_update_bytes (copy8w_heap_update (Z.to_nat (U v)) (heap s) d i (src8 (heap s) source) j)).
  - destruct (bind_ok Run) as [vi [Index Rest]]; destruct (bind_ok Rest) as [ve [End Result]].
    destruct ((U vi <=? U ve)%Z && (U ve <=? Z.of_nat (List.length (src8 (heap s) source)))%Z); [|discriminate].
    inversion Result; subst; intro a; reflexivity.
  - destruct (bind_ok Run) as [u [Tier Rest0]]; destruct (bind_ok Rest0) as [j [Index Rest1]];
      destruct (bind_ok Rest1) as [v [Value Result]].
    destruct ((U j/2 <? Z.of_nat (List.length (words (heap s) (tierA a u))))%Z); [|discriminate].
    inversion Result; subst; intro b; reflexivity.
Qed.

Theorem exec_no_byte_writes p fuel : programNoByteWrites p=true -> ByteSound (exec p fuel).
Proof.
  intro Program; induction fuel as [|fuel IH]; [intros c s r t No Run; discriminate|].
  apply step_no_byte_writes; assumption.
Qed.

Theorem call_no_byte_writes p fuel name args s values t : programNoByteWrites p=true ->
  invoke p (exec p fuel) name args s=Ok (values,t) -> BytePreserved s t.
Proof. intros Program Run; eapply invoke_byte_preserved; [exact Program|apply exec_no_byte_writes,Program|exact Run]. Qed.

Print Assumptions call_no_byte_writes.
End AguaLNoByteWrites.
