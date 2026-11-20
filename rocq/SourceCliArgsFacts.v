(** Derived CLI configuration invariants: both legal modes, positive
    worker counts and unconditional help precedence over argument errors. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceCliArgs SourceCliNat.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCliArgsFacts.
Import SourceCliArgs.
Definition Good a:=(mode a=ModeVerified \/ mode a=ModeTrusted) /\ forall n,jobs a=Some n->0<n.
Definition resultGood(r:Args+Args):=match r with inl a|inr a=>Good a end.
Lemma initial:Good SourceCliArgs.initial.
Proof. split;[left;reflexivity|intros n Bad;discriminate]. Qed.
Lemma jobs_positive text n:jobsCount text=inr n->0<n.
Proof.
 unfold jobsCount;destruct(SourceCliNat.toNat text)as[[|value]|];try discriminate;intro Run;injection Run;intro;subst n;lia.
Qed.
Lemma step text a:Good a->resultGood(SourceCliArgs.step text a).
Proof.
 intros[Mode Count];unfold SourceCliArgs.step.
 destruct(equal text(lit("--verified"%string)));[split;[left;reflexivity|exact Count]|].
 destruct(equal text(lit("--trusted"%string)));[split;[right;reflexivity|exact Count]|].
 destruct(equal text(lit("--progress"%string)));[split;assumption|].
 destruct(equal text(lit("--no-mark-persistent"%string)));[split;assumption|].
 destruct(strip(lit("--progress="%string))text)as[value|].
 - destruct(progressStride value);split;assumption.
 - destruct(strip(lit("--jobs="%string))text)as[value|].
   + destruct(jobsCount value)as[error|n]eqn:Parsed;[split;assumption|].
     split;[exact Mode|intros k Equal;injection Equal;intro;subst k;exact(jobs_positive value n Parsed)].
   + destruct(equal text(lit("--jobs"%string)));[split;assumption|].
     destruct(strip[45]text);split;assumption.
Qed.
Theorem parse argv:forall a,Good a->Good(SourceCliArgs.parse argv a).
Proof.
 induction argv as[|text argv IH];intros a Valid;[exact Valid|cbn[SourceCliArgs.parse]].
 pose proof(step text a Valid)as Next;destruct(SourceCliArgs.step text a);[exact Next|apply IH;exact Next].
Qed.
Theorem workers a hw:Good a->0<workerCount a hw.
Proof.
 intros[_ Count];unfold workerCount;destruct(jobs a)as[n|]eqn:Jobs;[apply Count;reflexivity|].
 destruct(hw=?0)eqn:Zero;[lia|apply Nat.eqb_neq in Zero;lia].
Qed.
Theorem dispatch_workers argv hw file selectedMode stride count skipMark:
 dispatch argv hw=Check file selectedMode stride count skipMark->0<count.
Proof.
 unfold dispatch;destruct(existsb(fun s=>equal s(lit("--help"%string)))argv);[discriminate|].
 destruct(bad(SourceCliArgs.parse argv SourceCliArgs.initial));[discriminate|].
 destruct(files(SourceCliArgs.parse argv SourceCliArgs.initial))as[|f[|g rest]];try discriminate.
 intro Run;inversion Run;subst count;apply workers,parse,initial.
Qed.
Lemma equal_refl text:equal text text=true.
Proof. induction text;[reflexivity|cbn[equal];rewrite Nat.eqb_refl,IHtext;reflexivity]. Qed.
Theorem help argv hw:In(lit("--help"%string))argv->dispatch argv hw=Help.
Proof.
 intro Inside;unfold dispatch;assert(Found:existsb(fun s=>equal s(lit("--help"%string)))argv=true).
 {apply existsb_exists;exists(lit("--help"%string));split;[exact Inside|apply equal_refl]. }
 rewrite Found;reflexivity.
Qed.
End SourceCliArgsFacts.
Print Assumptions SourceCliArgsFacts.dispatch_workers.
Print Assumptions SourceCliArgsFacts.help.
