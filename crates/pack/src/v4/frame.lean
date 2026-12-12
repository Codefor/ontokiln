import Std

/-! Header fields use byte offsets 0, 8, 12 and 20. On disk, the checksum
    covers precisely the subsequent payload. Publication has a commit point:
    failure to sync the directory after installation cannot undo installation. -/
namespace PackFrame

variable {B S E : Type}

inductive Event (B : Type) where
  | magic
  | version (v : Nat)
  | length (n : Nat)
  | digest (body : List B)
  | bytes (body : List B)
  | syncFile
  | installNoReplace
  | syncDirectory

def protocol (body : List B) : List (Event B) :=
  [.magic, .version 4, .length body.length, .digest body, .bytes body,
   .syncFile, .installNoReplace, .syncDirectory]

abbrev Action (B S E : Type) := S → Event B → Except E Unit × S

def execute (act : Action B S E) (s : S) : List (Event B) → Except E Unit × S
  | [] => (.ok (), s)
  | cmd :: rest =>
    match act s cmd with
    | (.error e, next) => (.error e, next)
    | (.ok _, next) => execute act next rest

structure Codec (B : Type) where
  magic : List B → Bool
  little32 : List B → Nat
  little64 : List B → Nat
  sha256 : List B → List B

inductive Outcome (B : Type) where
  | truncated | badMagic | version (v : Nat) | length | checksum | body (payload : List B)

def read [DecidableEq B] (codec : Codec B) (bytes : List B) : Outcome B :=
  let body := bytes.drop 52
  let version := codec.little32 ((bytes.drop 8).take 4)
  let size := codec.little64 ((bytes.drop 12).take 8)
  if bytes.length < 52 then .truncated
  else if !codec.magic (bytes.take 8) then .badMagic
  else if version ≠ 4 then .version version
  else if size ≠ body.length then .length
  else if codec.sha256 body ≠ (bytes.drop 20).take 32 then .checksum
  else .body body

end PackFrame
