(** Source newline-locality contract from Verify/Frontend/Local.lean.
    The equivalent single-result form preserves both verdicts and their exact
    suffix. A generic guarded-loop rule supplies the shared induction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ScanLineLocal.
Definition Suffix(r l:Bytes):Prop:=exists pre,l=pre++r.
Lemma suffix_refl:forall l,Suffix l l.
Proof. intro;exists[];reflexivity. Qed.
Lemma suffix_cons:forall c l,Suffix l(c::l).
Proof. intros;exists[c];reflexivity. Qed.
Lemma suffix_trans:forall a b c,Suffix a b->Suffix b c->Suffix a c.
Proof. intros a b c[p A][q B];exists(q++p);rewrite B,A,app_assoc;reflexivity. Qed.
Lemma suffix_length:forall a b,Suffix a b->length a<=length b.
Proof. intros a b[p E];rewrite E,length_app;lia. Qed.
Lemma suffix_no_newline:forall r l,Suffix r l->~In 10 l->~In 10 r.
Proof. intros r l[p E]none found;apply none;rewrite E;apply in_or_app;right;assumption. Qed.
Lemma no_newline_tail:forall c l,~In 10(c::l)->~In 10 l.
Proof. intros c l none found;apply none;right;assumption. Qed.
Lemma suffix_drop:forall p l,Suffix(Scan.dropWhile p l)l.
Proof.
 intros p l;induction l as[|c l ih];[apply suffix_refl|].
 cbn[Scan.dropWhile];destruct(p c);[eapply suffix_trans;[exact ih|apply suffix_cons]|apply suffix_refl].
Qed.
Lemma take_append:forall p,p 10=false->forall l x,
 Scan.takeWhile p(l++10::x)=Scan.takeWhile p l.
Proof. intros p stop l;induction l as[|c l ih];intro x;cbn[app Scan.takeWhile];[rewrite stop;reflexivity|destruct(p c);[rewrite ih|];reflexivity]. Qed.
Lemma drop_append:forall p,p 10=false->forall l x,
 Scan.dropWhile p(l++10::x)=Scan.dropWhile p l++10::x.
Proof. intros p stop l;induction l as[|c l ih];intro x;cbn[app Scan.dropWhile];[rewrite stop;reflexivity|destruct(p c);[apply ih|reflexivity]]. Qed.
Lemma split_first:forall l,In 10 l->exists pre tail,l=pre++10::tail/\~In 10 pre.
Proof.
 induction l as[|c l ih];intro found;[contradiction|].
 destruct(Nat.eq_dec c 10)as[newline|other].
 - subst c;exists[],l;split;[reflexivity|intro H;contradiction].
 - destruct found as[impossible|found];[congruence|].
   destruct(ih found)as[pre[tail[E none]]];exists(c::pre),tail;split;[cbn;rewrite E;reflexivity|].
   intros[bad|bad];[congruence|contradiction].
Qed.
Definition lift{A}(tail:Bytes)(r:NRes A):NRes A:=match r with
 |ok value rest=>ok value(rest++tail)|err tag rest=>err tag(rest++tail)end.
Definition At{A}(f:Bytes->NRes A)(l:Bytes):Prop:=exists result,
 Suffix(resultRest result)l/\forall x,f(l++10::x)=lift(10::x)result.
Definition Holds{A}(f:Bytes->NRes A):Prop:=forall l,~In 10 l->At f l.
Definition LocalAt{A}(f:Bytes->NRes A)(l r:Bytes):Prop:=
 (exists value,forall x,f(l++10::x)=ok value(r++10::x))\/
 (exists tag,forall x,f(l++10::x)=err tag(r++10::x)).
Theorem source_contract:forall A(f:Bytes->NRes A)l,
 At f l<->exists r,Suffix r l/\LocalAt f l r.
Proof.
 intros A f l;split.
 - intros[[value rest|tag rest][suffix same]];exists rest;split;[exact suffix|left;exists value;exact same|exact suffix|right;exists tag;exact same].
 - intros[r[suffix[[value same]|[tag same]]]];[exists(ok value r)|exists(err tag r)];split;assumption.
Qed.
Lemma mapped:forall A B(f:Bytes->NRes A)(g:A->B),Holds f->Holds(fun l=>resultMap g(f l)).
Proof.
 intros A B f g local l none;destruct(local l none)as[result[suffix same]].
 exists(resultMap g result);destruct result;split;try exact suffix;intro x;rewrite same;reflexivity.
Qed.
Definition liftStep{State A}(tail:Bytes)(step:Scan.LoopStep State A):Scan.LoopStep State A:=match step with
 |Scan.Finished r=>Scan.Finished(lift tail r)|Scan.Continue rest st=>Scan.Continue(rest++tail)st end.
Definition stepRest{State A}(step:Scan.LoopStep State A):Bytes:=match step with
 |Scan.Finished r=>resultRest r|Scan.Continue rest _=>rest end.
Definition StepAt{State A}(step:Bytes->State->Scan.LoopStep State A)(l:Bytes)(st:State):Prop:=
 exists result,Suffix(stepRest result)l/\forall x,step(l++10::x)st=liftStep(10::x)result.
Theorem loop:forall State A(step:Bytes->State->Scan.LoopStep State A),
 (forall l st,~In 10 l->StepAt step l st)->forall st,Holds(fun l=>Scan.run step l st).
Proof.
 intros State A step local.
 assert(bounded:forall n l st,length l<n->~In 10 l->At(fun input=>Scan.run step input st)l).
 { intro n;induction n as[|n ih];intros l st bound none;[lia|].
   destruct(local l st none)as[result[suffix same]].
   destruct result as[result|rest next].
   - exists result;split;[exact suffix|intro x;rewrite Scan.run_unfold,same;reflexivity].
   - destruct(length rest<?length l)eqn:advance.
     + apply Nat.ltb_lt in advance.
       destruct(ih rest next ltac:(lia)(suffix_no_newline rest l suffix none))as[result[outside computed]].
       exists result;split;[eapply suffix_trans;[exact outside|exact suffix]|].
       intro x;rewrite Scan.run_unfold,same;cbn[liftStep].
       assert(test:(length(rest++10::x)<?length(l++10::x))=true)by(apply Nat.ltb_lt;rewrite !length_app;cbn;lia).
       rewrite test;apply computed.
     + apply Nat.ltb_ge in advance;exists(err noProgress l);split;[apply suffix_refl|].
       intro x;rewrite Scan.run_unfold,same;cbn[liftStep].
       assert(test:(length(rest++10::x)<?length(l++10::x))=false)by(apply Nat.ltb_ge;rewrite !length_app;cbn;lia).
       rewrite test;reflexivity. }
 intros st l none;eapply(bounded(S(length l)));[lia|exact none].
Qed.
End ScanLineLocal.
Print Assumptions ScanLineLocal.loop.
