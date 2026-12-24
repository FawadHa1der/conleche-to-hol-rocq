(** Public admission permits ordinary declarations under the two
    native hook names. Both checked arguments have the same type.
    Merely changing a lambda to its admitted reference can make WHNF
    decline, even for an opaque operator. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy WhnfPolicy
  Primitives SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows BottomWorld BottomView BottomSelf PrefixMatchAlias
  BottomCompare PrefixMatchBridge MotiveDeclHistory.
From Joint Require BottomAdmit BottomEntry BottomHistory BottomSelfBill BottomSelfPublic
  BottomCheck BottomDecision BottomInfer CrossBase ReferenceInfer ReferenceWhnf
  ReferencePublic PolicyHead.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition arg := NameNum NameAnon 18%N.
Definition exposed := definition HintOpaque.
Definition D b := arr b b.
Definition hook (open_:bool) :=
  if open_ then core_reduce_nat_name else core_reduce_bool_name.
Definition kind (open_:bool) := if open_ then exposed else opaque.
Definition fn b (open_:bool) :=
  if open_ then ident (D b) else Arrows.lam (D b) (ident b).
Definition init b := BottomAdmit.add [] arg exposed (ident b) (D b).
Definition table b d :=
  BottomAdmit.add (init b) (hook d) (kind d) (fn b d) (D (D b)).
Definition inputs b d :=
  [BottomAdmit.input arg exposed (ident b) (D b);
   BottomAdmit.input (hook d) (kind d) (fn b d) (D (D b))].
Definition setup b d := Nat.max
  (BottomAdmit.cost exposed (ident b) (D b))
  (BottomAdmit.cost (kind d) (fn b d) (D (D b))).
Definition applied d := EApp (EConst (hook d) []) (EConst arg []).
Definition inline b d := EApp (EConst (hook d) []) (body (ident b)).
Definition value b d := body (fn b d).

Lemma install b d f : setup b d<=f ->
  check_declarations f [] (inputs b d)=Accept (table b d).
Proof.
  unfold setup. intro le.
  assert (one:admit f [] (BottomAdmit.input arg exposed (ident b) (D b))=Accept (init b)).
  { apply BottomEntry.accepted. split;[reflexivity|]. split;[reflexivity|].
    split;[right;reflexivity|]. split;[lia|reflexivity]. }
  assert (two:admit f (init b) (BottomAdmit.input (hook d) (kind d) (fn b d) (D (D b)))=
               Accept (table b d)).
  { apply BottomEntry.accepted. split;[destruct d;reflexivity|].
    split;[destruct d;reflexivity|]. split;[right;destruct d;reflexivity|].
    split;[lia|reflexivity]. }
  unfold inputs. cbn [check_declarations]. rewrite one. cbn [Syntax.bind]. now rewrite two.
Qed.

Theorem certified_table b d : certifiable (table b d).
Proof.
  assert (one:certifiable (init b)).
  { apply (proj2 (BottomHistory.histories PrefixMatchBridge.start arg exposed (ident b) (D b))).
    split;[reflexivity|right;reflexivity]. }
  destruct one as [tr [E ok]].
  apply (proj2 (BottomHistory.histories ok (hook d) (kind d) (fn b d) (D (D b)))).
  split;[destruct d;reflexivity|right;destruct d;reflexivity].
Qed.

Lemma op b d : find_decl (hook d) (table b d)=
  Some (entry (kind d) (hook d) [] (paint (D (D b))) (value b d)).
Proof. destruct d;reflexivity. Qed.

Lemma seed b d : find_decl arg (table b d)=
  Some (entry exposed arg [] (paint (D b)) (body (ident b))).
Proof. destruct d;reflexivity. Qed.

Theorem blocked b d mode ps g f :
  whnf_method (checker_mode mode f (table b d) ps) g (applied d)=
  if 2<=?f then Decline UnsupportedExpression else Decline OutOfFuel.
Proof.
  destruct f as [|[|f]];[reflexivity|destruct mode;reflexivity|].
  change (run_whnf_rounds (whnf_round_limit mode)
    (whnf_round_step (checker_mode mode (S f) (table b d) ps) (S f) (table b d) ps g)
    (applied d)=Decline UnsupportedExpression).
  destruct (ReferenceWhnf.two mode) as [m eq]. rewrite eq.
  apply run_whnf_rounds_decline.
  apply (@PolicyHead.blocked _ _ _ _ _ (op b d) mode f ps g _).
  destruct d;reflexivity.
Qed.

Theorem direct b d mode ps g f :
  whnf_method (checker_mode mode f (table b d) ps) g (inline b d)=
  if 2<=?f then Accept (if d then body (ident b) else inline b d) else Decline OutOfFuel.
Proof. destruct f as [|[|f]],mode,d;reflexivity. Qed.

Theorem public b d ps g f :
  whnf f (table b d) ps g (applied d)=
    (if 2<=?f then Decline UnsupportedExpression else Decline OutOfFuel) /\
  whnf f (table b d) ps g (inline b d)=
    if 2<=?f then Accept (if d then body (ident b) else inline b d) else Decline OutOfFuel.
Proof.
  rewrite <-(@blocked b d NormalReduction ps g f),<-(@direct b d NormalReduction ps g f).
  destruct f as [|f];[split;reflexivity|]. unfold whnf. split;[reflexivity|].
  unfold inline. cbn [core_supported]. now rewrite BottomSelf.support.
Qed.

Print Assumptions install.
Print Assumptions certified_table.
Print Assumptions op.
Print Assumptions seed.
Print Assumptions blocked.
Print Assumptions direct.
Print Assumptions public.
