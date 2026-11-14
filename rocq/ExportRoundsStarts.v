(** Exact source startsGo and every prefix counter it publishes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsKeys ExportRoundsZero.
Import ListNotations ExportRoundsKeys.
Unset Implicit Arguments.
Module ExportRoundsStarts.
Definition next K a:=if count K=?0 then a else keyOf K(count K-1)+1.
Fixpoint collect ks a:=match ks with []=>[]|K::rest=>next K a::collect rest(next K a)end.
Definition go ks i a acc:=acc++collect(skipn i ks)a.
Definition spec ks a c:=fold_left(fun a K=>next K a)(firstn c ks)a.
Theorem source ks i a acc:go ks i a acc=
 if i<?length ks then let K:=nth i ks default in go ks(S i)(next K a)(acc++[next K a])else acc.
Proof.
 unfold go;destruct(i<?length ks)eqn:Inside.
 - apply Nat.ltb_lt in Inside;rewrite(ExportRoundsZero.skip_cons Keys default ks i Inside);cbn[collect].
   rewrite<-app_assoc;reflexivity.
 - apply Nat.ltb_ge in Inside;rewrite skipn_all2 by exact Inside;cbn[collect];apply app_nil_r.
Qed.
Theorem size ks:forall a,length(collect ks a)=length ks.
Proof. induction ks as[|K ks IH];intro a;cbn[collect length];[reflexivity|rewrite IH;reflexivity]. Qed.
Theorem at_prefix c:forall ks a,c<=length ks->nth c(a::collect ks a)0=spec ks a c.
Proof.
 induction c as[|c IH];intros[|K ks]a Bound;cbn[length]in Bound;try lia;
 cbn[nth collect spec firstn fold_left];try reflexivity;apply IH;lia.
Qed.
Theorem starts_at ks a c:c<=length ks->nth c(go ks 0 a[a])0=spec ks a c.
Proof. intro Bound;unfold go;cbn[skipn app];apply at_prefix;exact Bound. Qed.
Theorem spec_step ks a c K:nth_error ks c=Some K->spec ks a(S c)=next K(spec ks a c).
Proof.
 revert ks a;induction c as[|c IH];intros[|key ks]a Found;cbn[nth_error]in Found;try discriminate.
 - inversion Found;reflexivity.
 - cbn[spec firstn fold_left];apply IH;exact Found.
Qed.
End ExportRoundsStarts.
Print Assumptions ExportRoundsStarts.source.
Print Assumptions ExportRoundsStarts.starts_at.
