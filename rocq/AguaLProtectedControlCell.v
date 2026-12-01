(** Generalize the checked control-cell footprint to an arbitrary fixed cell;
    preservation follows through actual recursive calls and all store forms. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLBceState AguaLHeapUpdateDomains AguaLArenaMemory AguaLProtectedControlIndex AguaLProtectedArray.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLBceState AguaLHeapUpdateDomains AguaLArenaMemory AguaLProtectedControlIndex AguaLProtectedArray.
Unset Implicit Arguments.
Module AguaLProtectedControlCell.
Section Protected.
Variable protected:word.
Fixpoint controlSafeb (calls:string->bool) c:=match c with
| St64 a index _=>negb(Nat.eqb a 1)||controlCellIndexSafe protected index
| St64T a _ _ _|St32T a _ _ _=>negb(Nat.eqb a 1)
| Copy64 a _ _ _ _|Copy8W a _ _ _ _=>negb(Nat.eqb(warrArray a)1)
| Seq a b|Ite _ a b=>controlSafeb calls a && controlSafeb calls b
| While _ a=>controlSafeb calls a
| Call _ name _=>calls name
| _=>true end.
Definition ControlClosed calls p:=forall name fd,calls name=true->lookup p name=Some fd->controlSafeb calls(body fd)=true.
Definition controlProgramSafeb calls(p:program):=
 forallb(fun entry=>negb(calls(fst entry))||controlSafeb calls(body(snd entry)))p.
Theorem control_program_closed calls p:
 controlProgramSafeb calls p=true->ControlClosed calls p.
Proof.
 induction p as[|[name fd]rest IH];intros Program selected found Allowed Lookup;[discriminate|].
 cbn[controlProgramSafeb forallb fst snd]in Program;apply andb_true_iff in Program as[Head Tail].
 cbn[lookup]in Lookup;destruct(String.eqb selected name)eqn:Equal.
 - apply String.eqb_eq in Equal;subst selected;injection Lookup as Same;subst found.
   rewrite Allowed in Head;exact Head.
 - exact(IH Tail selected found Allowed Lookup).
Qed.
Definition ControlPreserved s t:=readWord(heap t)(tier0 1)protected=readWord(heap s)(tier0 1)protected.
Definition ControlSound calls(k:stmt->state->result(signal*state)):=
 forall c s r t,controlSafeb calls c=true->k c s=Ok(r,t)->ControlPreserved s t.
Lemma control_preserved_trans s t u:ControlPreserved s t->ControlPreserved t u->ControlPreserved s u.
Proof. unfold ControlPreserved;intros A B;rewrite B,A;reflexivity. Qed.
Lemma control_update m final destination:
 WordHeapUpdate m final destination->arr destination<>1%nat->
 readWord final(tier0 1)protected=readWord m(tier0 1)protected.
Proof.
 intros Update Other;unfold readWord;rewrite(word_update_other Update);[reflexivity|].
 intro Same;apply(f_equal arr)in Same;cbn[arr tier0]in Same;congruence.
Qed.
Lemma invoke_control_preserved calls p k name args s values t:
 ControlClosed calls p->ControlSound calls k->calls name=true->
 invoke p k name args s=Ok(values,t)->ControlPreserved s t.
Proof.
 intros Closed Sound Allowed Run;unfold invoke in Run.
 destruct(lookup p name)as[fd|]eqn:Lookup;[|discriminate].
 destruct(bind_ok Run)as[[r u][Body Result]];inversion Result;subst values t.
 exact(Sound _ _ _ _(Closed name fd Allowed Lookup)Body).
Qed.
Theorem step_control_preserved calls p k:
 ControlClosed calls p->ControlSound calls k->ControlSound calls(step p k).
Proof.
 intros Closed Sound c;induction c as[|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
 |es|xs f args|e|g e|a tier i e|dest di source si n|dest di source si n|x source i e classes|a tier i e];
 intros s r t Safe Run;cbn[controlSafeb]in Safe;cbn[step]in Run.
 - inversion Run;subst;reflexivity.
 - destruct(bind_ok Run)as[v[Value Result]];inversion Result;subst;reflexivity.
 - destruct(bind_ok Run)as[j[Index Rest]];destruct(bind_ok Rest)as[v[Value Result]].
   destruct(bound j(bytes(heap s)a));[|discriminate];inversion Result;subst;reflexivity.
 - destruct(bind_ok Run)as[j[Index Rest]];destruct(bind_ok Rest)as[v[Value Result]].
   destruct(bound j(words(heap s)(tier0 a)));[|discriminate];inversion Result;subst.
   apply orb_true_iff in Safe as[Other|IndexSafe].
   + apply negb_true_iff in Other;apply Nat.eqb_neq in Other.
     exact(control_update _ _(tier0 a)(set64_heap_update _ _ _ _)Other).
   + unfold ControlPreserved;destruct(Nat.eq_dec a 1)as[Same|Other].
     * subst a;apply read_word_set64_index;exact(control_cell_index_safe protected i s j IndexSafe Index).
     * exact(control_update _ _(tier0 a)(set64_heap_update _ _ _ _)Other).
 - apply andb_true_iff in Safe as[C D];destruct(bind_ok Run)as[[sig mid][First Rest]].
   pose proof(IHc _ _ _ C First)as Keep;destruct sig.
   + eapply control_preserved_trans;[exact Keep|apply IHd with(r:=r);assumption].
   + inversion Rest;subst;exact Keep.
   + inversion Rest;subst;exact Keep.
 - apply andb_true_iff in Safe as[C D];destruct(bind_ok Run)as[value[Condition Branch]];destruct value;
   [apply IHc with(r:=r)|apply IHd with(r:=r)];assumption.
 - destruct(bind_ok Run)as[value[Condition Branch]];destruct value.
   + destruct(bind_ok Branch)as[[sig mid][Body Rest]];pose proof(IHc _ _ _ Safe Body)as Keep;destruct sig.
     * eapply control_preserved_trans;[exact Keep|apply Sound with(c:=While b c)(r:=r);assumption].
     * inversion Rest;subst;exact Keep.
     * inversion Rest;subst;exact Keep.
   + inversion Branch;subst;reflexivity.
 - inversion Run;subst;reflexivity.
 - destruct(bind_ok Run)as[vs[Values Result]];inversion Result;subst;reflexivity.
 - destruct(bind_ok Run)as[vs[Args Rest]];destruct(bind_ok Rest)as[[rs mid][Call Result]].
   inversion Result;subst;unfold ControlPreserved;rewrite setLocs_heap.
   exact(invoke_control_preserved calls p k f vs s rs mid Closed Sound Safe Call).
 - destruct(bind_ok Run)as[v[Value Impossible]];discriminate.
 - destruct(bind_ok Run)as[v[Value Result]];inversion Result;subst;reflexivity.
 - destruct(bind_ok Run)as[u[Tier Rest0]];destruct(bind_ok Rest0)as[j[Index Rest1]];destruct(bind_ok Rest1)as[v[Value Result]].
   destruct(bound j(words(heap s)(tierA a u)));[|discriminate];inversion Result;subst.
   apply negb_true_iff in Safe;apply Nat.eqb_neq in Safe.
   exact(control_update _ _(tierA a u)(set64_heap_update _ _ _ _)Safe).
 - destruct(bind_ok Run)as[d[Dest Rest0]];destruct(bind_ok Rest0)as[i[Index Rest1]];
   destruct(bind_ok Rest1)as[a[Source Rest2]];destruct(bind_ok Rest2)as[j[Start Rest3]];destruct(bind_ok Rest3)as[v[Count Result]].
   destruct(blockBound i v(words(heap s)d)&&blockBound j v(words(heap s)a));[|discriminate];inversion Result;subst.
   apply negb_true_iff in Safe;apply Nat.eqb_neq in Safe.
   assert(Other:arr d<>1%nat)by(rewrite(eval_warr_array dest s d Dest);exact Safe).
   exact(control_update _ _ d(copy64_heap_update(Z.to_nat(U v))_ _ _ _ _)Other).
 - destruct(bind_ok Run)as[d[Dest Rest0]];destruct(bind_ok Rest0)as[i[Index Rest1]];
   destruct(bind_ok Rest1)as[j[Start Rest2]];destruct(bind_ok Rest2)as[v[Count Result]].
   destruct(blockBound i v(words(heap s)d)&&blockBound j v(src8(heap s)source));[|discriminate];inversion Result;subst.
   apply negb_true_iff in Safe;apply Nat.eqb_neq in Safe.
   assert(Other:arr d<>1%nat)by(rewrite(eval_warr_array dest s d Dest);exact Safe).
   exact(control_update _ _ d(copy8w_heap_update(Z.to_nat(U v))_ _ _ _ _)Other).
 - destruct(bind_ok Run)as[vi[Index Rest]];destruct(bind_ok Rest)as[ve[End Result]].
   destruct((U vi<=?U ve)%Z&&(U ve<=?Z.of_nat(List.length(src8(heap s)source)))%Z);[|discriminate].
   inversion Result;subst;reflexivity.
 - destruct(bind_ok Run)as[u[Tier Rest0]];destruct(bind_ok Rest0)as[j[Index Rest1]];destruct(bind_ok Rest1)as[v[Value Result]].
   destruct((U j/2<?Z.of_nat(List.length(words(heap s)(tierA a u))))%Z);[|discriminate];inversion Result;subst.
   apply negb_true_iff in Safe;apply Nat.eqb_neq in Safe.
   exact(control_update _ _(tierA a u)(set32_heap_update _ _ _ _)Safe).
Qed.
Theorem exec_control_preserved calls p fuel:
 ControlClosed calls p->ControlSound calls(exec p fuel).
Proof. intro Closed;induction fuel as[|fuel IH];[intros c s r t Safe Run;discriminate|]. apply step_control_preserved;assumption. Qed.
Theorem call_control_preserved calls p fuel name args s values t:
 ControlClosed calls p->calls name=true->
 invoke p(exec p fuel)name args s=Ok(values,t)->ControlPreserved s t.
Proof. intros Closed Allowed Run;eapply invoke_control_preserved;[exact Closed|apply exec_control_preserved;exact Closed|exact Allowed|exact Run]. Qed.
End Protected.
End AguaLProtectedControlCell.
Print Assumptions AguaLProtectedControlCell.call_control_preserved.
