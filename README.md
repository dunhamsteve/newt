
# Newt

Newt is a self hosted, dependently typed programming language that compiles to javascript or scheme. It is
my first attempt to write a programming language.

The design is heavily informed by Idris and Andras Kovács' Elaboration Zoo. 

The theory is MLTT with an erased modality:

- Type in type
- Inductive types with dependent pattern matching
- Implicits solved by pattern unification
- An erased modality based on "[Type Theory with Erasure](https://arxiv.org/abs/2605.00655)" by Constatine Theocharis and Edwin Brady.

Features include:

- Typeclass-like mechanism based on auto implicits (similar to Idris)
- LSP server
- [A web playground](https://dunhamsteve.github.io/newt)
- Compiles to javascript or chez scheme
- Deriving mechanism for `Show`, `Eq`, and `Ord`.
- Optimization of some inductive types:
  - Nat-shaped and enum shaped types (after erasure) become numbers at runtime
  - Newtype-shaped types are unwrapped
  - cons-cell shaped types become cons cells
- Agda-like mixfix notation
- Automatic insertion of delay and force for `Lazy x` types
 
## Sample code

- [src](src) contains a copy of newt written in newt
- [playground/samples](playground/samples) contains miscellaneous samples from the web playground
- [aoc2024](aoc2024) contains solutions for 2024 Advent of Code in newt, the first code I wrote in Newt
- [tests](tests) contains test cases
- [todomvc](todomvc) Contains a TodoMVC example with a small Elm-like framework that I called "spruce"

## Building

The command `make newt` will compile `./build/newt.js` using a bootstrap copy in the `bootstrap` directory. A second stage can be run with `make newt2`, compiling newt with `build/newt.js`. And a third stage with `make newt3`.

The `make lsp` command will create `newt-vscode-lsp/dist/lsp.js`, which is the LSP server for newt. 

The source for a vscode extension is found in `newt-vscode-lsp`. Running `make vscode` will build and install it.  It embeds the LSP.

Tests cane be run with `make test`.  The tests have an expected succesful output in a `.golden` file or expected failure output in a `.fail` file.

## Playground

The web playground is found in the `playground` directory. It uses the original version of newt, which takes advantage of Idris' tail call optimization.

- `npm install` will pull down dependencies.
- `./build` will build the web workers and install sample files (`make` must be run in root first).
- `npx vite` will run the dev server.

# Implementation details

## Overview

I'm doing Type in Type for now.

The parsing is done with a combinator parser, with mixfix handled by a variation on pratt parsing. I parse and process one level declaration at a time for error recovery.

The raw syntax is `Raw`. This is elaborated to `Tm`. There is a top level `TopContext` and a local `Context` that is used during elaboration. The top level context uses names, and type checking uses deBruijn indices for `Tm` and levels for `Val`. 

For compilation:

- lambdas from `where` clauses are lifted to top level 
- `Tm` is converted to `CExp`. I uncurry top level functions and remove erased values at this time. 
- Mutual tail calls are turned into `while` loops
- The `CExp` are turned into `JSExp` which is javascript AST.

## Case Tree Building

Case tree building is inspired by Jesper Cockx "Elaborating Dependent (Co)pattern Matching" with some changes:

- Indexes on the inductive types instead of matching on equalities
- Support for literals (which must have a default clause)
- Unmentioned constructors that covered by a default clause are processed at once
- A hack for substitution that updates the environment and leverages NbE. (Turning a bind into a define.)

## Autos

Auto implicits are denoted by double braces `{{}}`.  They are solved by searching for hinted functions that return a type headed by the same type constructor and have only implicit and auto implicit arguments. It tries to solve the implicit with each candidate by checking it against the type, allowing one level of constraint to be checked. If exactly one works, it will take that as a solution and proceed.

I stop at one constraint to try to reduce cases where a type mismatch gets turned into an auto failing to be solved.

The sugar for `do` blocks uses the `>>=` operator, which is defined on the `Monad` interface in the `Prelude`.

## References

"Elaboration Zoo" by András Kovács was my primary resource for typechecking and elaboration. In particular pattern unification and handling of implicits is based on it.

"Elaborating Dependent (Co)pattern Matching" by Jesper Cockx and Andreas Abel describes elaborating case trees. Section 5.2 describes the algorithm.

"A prettier printer" by Philip Wadler was the basis of the pretty printer.

"[Type Theory with Erasure](https://arxiv.org/abs/2605.00655)" by Constatine Theocharis and Edwin Brady. I followed the "implicit" sample implementation for erasure. My original erasure implementation was somewhat ad-hoc and not integrated with type-checking.

There were many other resources and papers that I used to learn how dependent typed languages are built, but a lot of my knowledge came from making bug fixes and improvements to Idris.
