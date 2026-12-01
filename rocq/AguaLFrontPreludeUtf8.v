(** A complete checked decoder map establishes the prelude's UTF-8
    interpretation without enumerating a large structural proof term. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend SourcePreludeParse AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations AguaLFrontUtf8State.
Import ListNotations AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations AguaLFrontUtf8State.
Unset Implicit Arguments.
Module AguaLFrontPreludeUtf8.
Lemma option_map_related A B (f:A->option B) xs ys:
 optionMapM f xs=Some ys->Forall2(fun x y=>f x=Some y)xs ys.
Proof.
 revert ys;induction xs as[|x xs IH];intros ys Run.
 - cbn[optionMapM]in Run;injection Run as Same;subst ys;constructor.
 - cbn[optionMapM]in Run;destruct(f x)as[y|]eqn:Head;cbn[optionBind]in Run;[|discriminate].
   destruct(optionMapM f xs)as[rest|]eqn:Tail;[|discriminate].
   injection Run as Same;subst ys;constructor;[exact Head|apply IH;reflexivity].
Qed.
Definition decodeExprEntry(row:nat*Expr):option(nat*Expr):=option_map(pair(fst row))(decodeExpr(snd row)).
Lemma decode_expr_table raw rich:
 optionMapM decodeExprEntry raw=Some rich->Utf8ExprTable raw rich.
Proof.
 intro Run;apply option_map_related in Run;induction Run;[constructor|].
 constructor;[|exact IHRun];destruct x as[i e],y as[j f].
 change(i=j /\decodeExpr e=Some f);change(option_map(pair i)(decodeExpr e)=Some(j,f))in H.
 destruct(decodeExpr e)eqn:Read;cbn[option_map]in H;[|discriminate];injection H as Same Value;subst j f;split;reflexivity.
Qed.
Theorem prelude_utf8_exact:Utf8State SourcePreludeParse.state SourcePreludeParse.state.
Proof.
 constructor;try reflexivity.
 - apply decode_expr_table;vm_compute;reflexivity.
 - apply option_map_related;vm_compute;reflexivity.
Qed.
End AguaLFrontPreludeUtf8.
Print Assumptions AguaLFrontPreludeUtf8.prelude_utf8_exact.
