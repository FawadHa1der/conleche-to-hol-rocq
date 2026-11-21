(** A checked source footprint preserves an entire word-array family through
    recursive calls, loops, packed stores and bulk copies. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLBceState AguaLHeapUpdateDomains.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLBceState AguaLHeapUpdateDomains.
Unset Implicit Arguments.
Module AguaLProtectedArray.
Definition warrArray a:=match a with Plain n|Tier n _=>n end.
Fixpoint arraySafeb protected (calls:string->bool) c:=match c with
| St64 a _ _|St64T a _ _ _|St32T a _ _ _=>negb(Nat.eqb a protected)
| Copy64 a _ _ _ _|Copy8W a _ _ _ _=>negb(Nat.eqb(warrArray a)protected)
| Seq a b|Ite _ a b=>arraySafeb protected calls a && arraySafeb protected calls b
| While _ a=>arraySafeb protected calls a
| Call _ name _=>calls name
| _=>true end.
Definition ArrayClosed protected calls p:=forall name fd,calls name=true->lookup p name=Some fd->arraySafeb protected calls(body fd)=true.
Definition arrayProgramSafeb protected calls(p:program):=
 forallb(fun entry=>negb(calls(fst entry))||arraySafeb protected calls(body(snd entry)))p.
Theorem array_program_closed protected calls p:
 arrayProgramSafeb protected calls p=true->ArrayClosed protected calls p.
Proof.
 induction p as[|[name fd]rest IH];intros Program selected found Allowed Lookup;[discriminate|].
 cbn[arrayProgramSafeb forallb fst snd]in Program;apply andb_true_iff in Program as[Head Tail].
 cbn[lookup]in Lookup;destruct(String.eqb selected name)eqn:Equal.
 - apply String.eqb_eq in Equal;subst selected;injection Lookup as Same;subst found.
   rewrite Allowed in Head;exact Head.
 - exact(IH Tail selected found Allowed Lookup).
Qed.
Definition ArrayPreserved protected s t:=forall a,arr a=protected->words(heap t)a=words(heap s)a.
Definition ArraySound protected calls(k:stmt->state->result(signal*state)):=
 forall c s r t,arraySafeb protected calls c=true->k c s=Ok(r,t)->ArrayPreserved protected s t.
Lemma array_preserved_trans protected s t u:ArrayPreserved protected s t->ArrayPreserved protected t u->ArrayPreserved protected s u.
Proof. intros A B a Same;rewrite(B a Same),(A a Same);reflexivity. Qed.
Lemma eval_warr_array a s value:evalWarr a s=Ok value->arr value=warrArray a.
Proof.
 destruct a;cbn[evalWarr warrArray];intro Run.
 - injection Run as Equal;subst value;reflexivity.
 - destruct(bind_ok Run)as[u[Read Result]];injection Result as Equal;subst value;reflexivity.
Qed.
Lemma protected_update protected m final destination:
 WordHeapUpdate m final destination->arr destination<>protected->
 forall a,arr a=protected->words final a=words m a.
Proof. intros Update Other a Same;apply(word_update_other Update);intro Equal;subst a;contradiction. Qed.
Lemma invoke_array_preserved protected calls p k name args s values t:
 ArrayClosed protected calls p->ArraySound protected calls k->calls name=true->
 invoke p k name args s=Ok(values,t)->ArrayPreserved protected s t.
Proof.
 intros Closed Sound Allowed Run;unfold invoke in Run.
 destruct(lookup p name)as[fd|]eqn:Lookup;[|discriminate].
 destruct(bind_ok Run)as[[r u][Body Result]];inversion Result;subst values t.
 exact(Sound _ _ _ _(Closed name fd Allowed Lookup)Body).
Qed.
Theorem step_array_preserved protected calls p k:
 ArrayClosed protected calls p->ArraySound protected calls k->ArraySound protected calls(step p k).
Proof.
 intros Closed Sound c;induction c as[|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
 |es|xs f args|e|g e|a tier i e|dest di source si n|dest di source si n|x source i e classes|a tier i e];
 intros s r t Safe Run;cbn[arraySafeb]in Safe;cbn[step]in Run.
 - inversion Run;subst;intros a Same;reflexivity.
 - destruct(bind_ok Run)as[v[Value Result]];inversion Result;subst;intros a Same;reflexivity.
 - destruct(bind_ok Run)as[j[Index Rest]];destruct(bind_ok Rest)as[v[Value Result]].
   destruct(bound j(bytes(heap s)a));[|discriminate];inversion Result;subst;intros b Same;reflexivity.
 - destruct(bind_ok Run)as[j[Index Rest]];destruct(bind_ok Rest)as[v[Value Result]].
   destruct(bound j(words(heap s)(tier0 a)));[|discriminate];inversion Result;subst.
   apply negb_true_iff in Safe;apply Nat.eqb_neq in Safe.
   exact(protected_update protected _ _(tier0 a)(set64_heap_update _ _ _ _)Safe).
 - apply andb_true_iff in Safe as[C D];destruct(bind_ok Run)as[[sig mid][First Rest]].
   pose proof(IHc _ _ _ C First)as Keep;destruct sig.
   + eapply array_preserved_trans;[exact Keep|apply IHd with(r:=r);assumption].
   + inversion Rest;subst;exact Keep.
   + inversion Rest;subst;exact Keep.
 - apply andb_true_iff in Safe as[C D];destruct(bind_ok Run)as[value[Condition Branch]];destruct value;
   [apply IHc with(r:=r)|apply IHd with(r:=r)];assumption.
 - destruct(bind_ok Run)as[value[Condition Branch]];destruct value.
   + destruct(bind_ok Branch)as[[sig mid][Body Rest]];pose proof(IHc _ _ _ Safe Body)as Keep;destruct sig.
     * eapply array_preserved_trans;[exact Keep|apply Sound with(c:=While b c)(r:=r);assumption].
     * inversion Rest;subst;exact Keep.
     * inversion Rest;subst;exact Keep.
   + inversion Branch;subst;intros a Same;reflexivity.
 - inversion Run;subst;intros a Same;reflexivity.
 - destruct(bind_ok Run)as[vs[Values Result]];inversion Result;subst;intros a Same;reflexivity.
 - destruct(bind_ok Run)as[vs[Args Rest]];destruct(bind_ok Rest)as[[rs mid][Call Result]].
   inversion Result;subst;intros a Same;rewrite setLocs_heap.
   exact(invoke_array_preserved protected calls p k f vs s rs mid Closed Sound Safe Call a Same).
 - destruct(bind_ok Run)as[v[Value Impossible]];discriminate.
 - destruct(bind_ok Run)as[v[Value Result]];inversion Result;subst;intros a Same;reflexivity.
 - destruct(bind_ok Run)as[u[Tier Rest0]];destruct(bind_ok Rest0)as[j[Index Rest1]];destruct(bind_ok Rest1)as[v[Value Result]].
   destruct(bound j(words(heap s)(tierA a u)));[|discriminate];inversion Result;subst.
   apply negb_true_iff in Safe;apply Nat.eqb_neq in Safe.
   exact(protected_update protected _ _(tierA a u)(set64_heap_update _ _ _ _)Safe).
 - destruct(bind_ok Run)as[d[Dest Rest0]];destruct(bind_ok Rest0)as[i[Index Rest1]];
   destruct(bind_ok Rest1)as[a[Source Rest2]];destruct(bind_ok Rest2)as[j[Start Rest3]];destruct(bind_ok Rest3)as[v[Count Result]].
   destruct(blockBound i v(words(heap s)d)&&blockBound j v(words(heap s)a));[|discriminate];inversion Result;subst.
   apply negb_true_iff in Safe;apply Nat.eqb_neq in Safe.
   assert(Other:arr d<>protected)by(rewrite(eval_warr_array dest s d Dest);exact Safe).
   exact(protected_update protected _ _ d(copy64_heap_update(Z.to_nat(U v))_ _ _ _ _)Other).
 - destruct(bind_ok Run)as[d[Dest Rest0]];destruct(bind_ok Rest0)as[i[Index Rest1]];
   destruct(bind_ok Rest1)as[j[Start Rest2]];destruct(bind_ok Rest2)as[v[Count Result]].
   destruct(blockBound i v(words(heap s)d)&&blockBound j v(src8(heap s)source));[|discriminate];inversion Result;subst.
   apply negb_true_iff in Safe;apply Nat.eqb_neq in Safe.
   assert(Other:arr d<>protected)by(rewrite(eval_warr_array dest s d Dest);exact Safe).
   exact(protected_update protected _ _ d(copy8w_heap_update(Z.to_nat(U v))_ _ _ _ _)Other).
 - destruct(bind_ok Run)as[vi[Index Rest]];destruct(bind_ok Rest)as[ve[End Result]].
   destruct((U vi<=?U ve)%Z&&(U ve<=?Z.of_nat(List.length(src8(heap s)source)))%Z);[|discriminate].
   inversion Result;subst;intros a Same;reflexivity.
 - destruct(bind_ok Run)as[u[Tier Rest0]];destruct(bind_ok Rest0)as[j[Index Rest1]];destruct(bind_ok Rest1)as[v[Value Result]].
   destruct((U j/2<?Z.of_nat(List.length(words(heap s)(tierA a u))))%Z);[|discriminate];inversion Result;subst.
   apply negb_true_iff in Safe;apply Nat.eqb_neq in Safe.
   exact(protected_update protected _ _(tierA a u)(set32_heap_update _ _ _ _)Safe).
Qed.
Theorem exec_array_preserved protected calls p fuel:
 ArrayClosed protected calls p->ArraySound protected calls(exec p fuel).
Proof. intro Closed;induction fuel as[|fuel IH];[intros c s r t Safe Run;discriminate|]. apply step_array_preserved;assumption. Qed.
Theorem call_array_preserved protected calls p fuel name args s values t:
 ArrayClosed protected calls p->calls name=true->
 invoke p(exec p fuel)name args s=Ok(values,t)->ArrayPreserved protected s t.
Proof. intros Closed Allowed Run;eapply invoke_array_preserved;[exact Closed|apply exec_array_preserved;exact Closed|exact Allowed|exact Run]. Qed.
End AguaLProtectedArray.
Print Assumptions AguaLProtectedArray.call_array_preserved.
