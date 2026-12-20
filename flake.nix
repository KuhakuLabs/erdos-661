{
  description = "Reproduce the checks and paper for Erdős problem 661";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";

  outputs = { nixpkgs, ... }:
    let
      systems = [ "aarch64-darwin" "x86_64-darwin" "aarch64-linux" "x86_64-linux" ];
    in {
      devShells = nixpkgs.lib.genAttrs systems (system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          tools = with pkgs; [
            git
            python3
            (texliveSmall.withPackages (tex: [ tex.latexmk ]))
          ];
        in {
          # The paper and finite checks can run without downloading Mathlib.
          paper = pkgs.mkShell { packages = tools; };
          default = pkgs.mkShell {
            packages = tools ++ [ pkgs.lean4 pkgs.leanPackages.mathlib ];
          };
        });
    };
}
